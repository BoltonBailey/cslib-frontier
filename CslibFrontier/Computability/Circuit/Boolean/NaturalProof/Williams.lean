/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Crypto.Primitives.PRG.Circuit

import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Generator
import CslibFrontier.Computability.Circuit.Boolean.PPoly.Closure
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Complexity.Classes.PH.Meyer
import CslibFrontier.Computability.Complexity.Problems.BoundedHalting
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Constructivity is unavoidable for `NEXP` lower bounds (Williams 2013/2016)

In the Razborov–Rudich natural proofs framework [RazborovRudich1997], a combinatorial property
`C : ∀ n, Set (BooleanFunction n)` is *natural* against `P/poly` when it satisfies three
conditions: **usefulness** (`NaturalProof.IsUseful PPoly C`), **constructivity** (its truth-table
language `truthTableLanguage C` is efficiently decidable in the truth-table length `N = 2 ^ n`),
and **largeness** (`NaturalProof.IsLarge C`, holding for at least a `2 ^ (-O(n))` fraction of all
`2 ^ 2 ^ n` Boolean functions on `n` inputs).

Ryan Williams [Williams2016] (Theorem 1.1; STOC 2013; arXiv:1212.1891v3, pp. 2, 11, 16) proved that
for typical nonuniform circuit classes—here instantiated at De Morgan `P/poly`—**constructivity and
usefulness are unavoidable** for `NEXP` circuit lower bounds:

$$\mathsf{NEXP} \not\subseteq \mathsf{P/poly} \iff
  \exists C,\ (\exists^\infty n,\ (C\ n).\mathrm{Nonempty}) \;\wedge\;
  \mathrm{IsUseful}\ \mathsf{PPoly}\ C \;\wedge\;
  \exists c,\ \mathrm{truthTableLanguage}\ C \in
    \mathsf{P}/(c \cdot (\lfloor \log_2 N \rfloor + 1)).$$

Here `N = 2 ^ n` is the length of a truth table on `n` variables, so `O(log N) = O(n)` bits of
advice are supplied per input length (`Cslib.Complexity.PWithAdvice`), which lies strictly inside
`P/poly` (`PWithAdvice_subset_PPoly`). Allowing `poly(N) = 2 ^ O(n)` bits of advice
(`P/poly`-constructivity without largeness) would make the right-hand side unconditionally true by
hardwiring a single Shannon-hard truth table per length.

Combined with the Razborov–Rudich natural proofs barrier (`not_isUseful_PPoly_of_isNatural`,
`not_isUseful_PPoly_of_isNatural_of_generator`), this shows that **largeness** is the property
that must be avoided under standard cryptographic assumptions: whenever exponentially secure
polynomial-size keyed function families (or subexponentially secure polynomial-size
length-doubling pseudorandom generators) exist, every `P/O(log N)`-constructive property useful
against `P/poly` fails `IsLarge` and `IsNatural PPoly`.

## Model and scope notes

* Circuit size counts all De Morgan gates (`AND`, `OR`, `NOT`, and constants), matching
  `Cslib.Circuits.Boolean.PPoly` and `Cslib.Circuits.Boolean.NaturalProof`.
* Uniform time is native binary multi-tape Turing machine polynomial time
  (`Turing.MultiTapeTM.ComputableInPolyTime`) with exact advice length
  `Cslib.Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))`.
* **Usefulness convention (`a.e.` vs. `i.o.`):** [Williams2016, arXiv:1212.1891v3, p. 2] states
  usefulness in the infinitely-often form (`∀ k, ∃ᶠ n, (C n).Nonempty ∧ ∀ g ∈ SIZE(n^k), g ∉ C n`)
  and notes the almost-everywhere convention in Footnote 10 (p. 9). This formalization follows
  `NaturalProof.IsUseful` (`∀ L ∈ PPoly, ∀ᶠ n, L.slice n ∉ C n`, i.e., `a.e.`-exclusion) paired
  with `∃ᶠ n, (C n).Nonempty` (cf.
  `CslibFrontier.Computability.Circuit.Boolean.NaturalProof.SelfReducible`). For the existential `↔`
  characterization (`not_NEXP_subset_PPolyOn_iff_exists_useful_PWithAdvice_log`) both conventions
  are equivalent because the forward direction constructs an `a.e.`-useful property; the standalone
  converse `not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log` takes the stronger `a.e.`-exclusion
  hypothesis `IsUseful PPoly C`.
* This module formalizes the `P/poly` instantiation of [Williams2016, Theorem 1.1] together with
  shared `E`-slice `P/1`-constructivity and singleton non-largeness lemmas reused by
  `CslibFrontier.Computability.Circuit.Boolean.NaturalProof.WilliamsLowDepth`.

## Main results

* `Cslib.Circuits.Boolean.exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn`:
  `EXP ⊄ P/poly` implies an infinitely-often nonempty, `P/1`-constructive, non-large property
  useful against `P/poly`.
* `Cslib.Circuits.Boolean.exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn`:
  `NEXP ⊄ P/poly` implies an infinitely-often nonempty, `P/O(log N)`-constructive property
  useful against `P/poly`.
* `Cslib.Circuits.Boolean.not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log`:
  conversely, any infinitely-often nonempty, `P/O(log N)`-constructive property with
  `IsUseful PPoly C` (`a.e.`-exclusion) implies `NEXP ⊄ P/poly`.
* `Cslib.Circuits.Boolean.not_NEXP_subset_PPolyOn_iff_exists_useful_PWithAdvice_log`:
  **Williams's theorem** [Williams2016, Theorem 1.1] for `P/poly`.
* `Cslib.Circuits.Boolean.not_isLarge_of_useful_PWithAdvice_log`,
  `Cslib.Circuits.Boolean.not_isLarge_of_useful_PWithAdvice_log_of_generator`:
  under exponentially secure polynomial-size keyed function families (or a subexponentially
  secure length-doubling PRG), every `P/O(log N)`-constructive property useful against `P/poly`
  fails largeness and `P/poly`-naturality.
* `Cslib.Circuits.Boolean.exists_useful_constructive_not_isLarge_of_not_NEXP_subset_PPolyOn`:
  combining Williams's theorem with Razborov–Rudich, `NEXP ⊄ P/poly` plus a subexponentially
  secure PRG yields a `P/O(log N)`-constructive (hence `P/poly`-constructive) property useful
  against `P/poly` that is not large.

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to construct random functions*][GGM1986]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [R. M. Karp, R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
* [R. R. Williams, *Natural proofs versus derandomization*][Williams2016]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Finset MCSP NaturalProof Complexity
open _root_.Turing _root_.Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Logic.PL

/-! ### Shared truth-table, usefulness, and succinct-tableau helpers -/

private theorem isUseful_PPoly_of_strictMono_pow_lt {C : ∀ n, Set (BooleanFunction n)}
    {seq : ℕ → ℕ} (hmono : StrictMono seq)
    (hsupp : ∀ n, (C n).Nonempty → ∃ d, n = seq d)
    (hhard : ∀ d, ∀ f ∈ C (seq d), seq d ^ d < complexity interpretation (single f)) :
    IsUseful PPoly C := by
  refine isUseful_PPoly_iff.2 fun s hs => ?_
  obtain ⟨a, k, hsle⟩ := polynomiallyBounded_iff_le.mp hs
  refine (eventually_ge_atTop (max (seq (2 * k + 1)) (max a 2))).mono fun n hn f hf => ?_
  obtain ⟨d, rfl⟩ := hsupp n ⟨f, hf⟩
  have hn2 : 2 ≤ seq d := (le_max_right a 2).trans ((le_max_right _ _).trans hn)
  exact lt_of_le_of_lt (calc s (seq d) ≤ a * (seq d + 1) ^ k := hsle (seq d)
    _ ≤ seq d * (seq d ^ 2) ^ k :=
        Nat.mul_le_mul ((le_max_left a 2).trans ((le_max_right _ _).trans hn))
          (Nat.pow_le_pow_left (by nlinarith) k)
    _ = seq d ^ (2 * k + 1) := by rw [← pow_mul, ← pow_succ', mul_comm]
    _ ≤ seq d ^ d := Nat.pow_le_pow_right (by omega)
        (hmono.le_iff_le.1 ((le_max_left _ _).trans hn))) (hhard d f hf)

/-- Any property holding for at most one Boolean function at every input length fails `IsLarge`. -/
theorem not_isLarge_of_ncard_le_one {C : ∀ n, Set (BooleanFunction n)}
    (hcard : ∀ n, (C n).ncard ≤ 1) : ¬ IsLarge C := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hlarge, hlt⟩ :=
    (hc.and (show PolynomiallyBounded (fun n => c * n) by fun_prop).eventually_lt_two_pow).exists
  exact (Nat.pow_lt_pow_right one_lt_two hlt).not_ge
    (hlarge.trans ((Nat.mul_le_mul_left _ (hcard n)).trans_eq (Nat.mul_one _)))

/-- A thinned singleton property along any schedule `nSeq : ℕ → ℕ` has at most one function at
every input length, so it is not large. -/
theorem not_isLarge_singletonSchedule (L : Language Bool) (nSeq : ℕ → ℕ) :
    ¬ IsLarge (fun n => {f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n}) :=
  not_isLarge_of_ncard_le_one fun n =>
    (Set.ncard_le_ncard (s := {f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n})
      (t := {L.slice n}) (fun _ h => h.2) (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- For any language `L ∈ E` and schedule `nSeq : ℕ → ℕ`, the thinned singleton property
`{f | (∃ d, n = nSeq d) ∧ f = L.slice n}` is decided in `P/1` (one advice bit flagging
`N = 2 ^ nSeq d`, scanning all `2 ^ m = N` inputs in time `N · 2 ^ O(m) = poly(N)`). -/
theorem truthTableLanguage_singletonSchedule_mem_PWithAdvice_one
    {L : Language Bool} (hL_E : (L : Set (List Bool)) ∈ Complexity.E encBits)
    (nSeq : ℕ → ℕ) :
    (truthTableLanguage (fun n => {f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n}) :
      Set (List Bool)) ∈ Complexity.PWithAdvice (fun _ => 1) := by
  classical
  let C : ∀ n, Set (BooleanFunction n) := fun n => {f | (∃ d, n = nSeq d) ∧ f = L.slice n}
  obtain ⟨k_L, hk_L⟩ := mem_E_iff.mp hL_E
  obtain ⟨g, hg_iff, hgO⟩ := exists_computableInO_of_mem_DTIME hk_L
  let adv : ℕ → List Bool := fun N => [decide (∃ m, N = 2 ^ m ∧ L.slice m ∈ C m)]
  let decider : List Bool × List Bool → Bool := fun p =>
    let m := Nat.log 2 p.2.length
    decide (p.1 = [true]) && decide (p.2.length = 2 ^ m) &&
      (BitString.enumList m).all fun z => decide (MCSP.tableValue p.2 z = g (z.take m))
  have hdec_pt : ComputableInPolyTime decider (encProd encBits encBits) encBool := by
    let encP := encProd encBits encBits
    have hm : ComputableInPolyTime (fun p : List Bool × List Bool => Nat.log 2 p.2.length)
        encP encUnary := by polytime
    have hTlen (p : List Bool × List Bool) : 2 ^ Nat.log 2 p.2.length ≤ (encP p).length + 1 :=
      ((Nat.pow_le_pow_right two_pos (Nat.log_mono_right (Nat.le_succ _))).trans
        (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))).trans (by enc_len [encP])
    have hlist := bitsEnumList_of_polyBounded hm ⟨fun len => len + 1, by fun_prop, hTlen⟩
    have hg_take := ComputableInOWithOutput.computableInPolyTime_take
      (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left k_L h)) hgO hm
      ⟨fun len => (len + 1) ^ k_L, by fun_prop, fun p => by
        simp only [Nat.mul_comm k_L, pow_mul]
        exact Nat.pow_le_pow_left (hTlen p) k_L⟩
    polytime [decider]
  refine ⟨adv, fun _ => rfl, {p | decider p = true}, ⟨decider, hdec_pt, fun _ => Iff.rfl⟩,
    fun T => ?_⟩
  by_cases hm : ∃ m, T.length = 2 ^ m
  · obtain ⟨m, hlen⟩ := hm
    refine Iff.trans
      ((by rw [MCSP.ofFn_truthTable_tableFunction hlen] :
          List.ofFn _ ∈ truthTableLanguage C ↔ T ∈ truthTableLanguage C).symm.trans
        (ofFn_mem_truthTableLanguage.trans (by rw [Equiv.symm_apply_apply]))) ?_
    simp only [Set.mem_ofPred_eq, encBits_apply, decider, adv, Bool.and_eq_true, decide_eq_true_eq,
      List.cons.injEq, and_true, List.all_eq_true, hlen, Nat.log_pow one_lt_two]
    refine ⟨fun hT => ⟨⟨m, rfl, hT.2 ▸ hT⟩, fun z hz => ?_⟩, fun ⟨⟨m', hm', hmC⟩, hall⟩ => ?_⟩
    · have hzlen : z.length = m := BitString.mem_enumList.mp hz
      rw [List.take_of_length_le hzlen.le, ← BitString.ofFn_ofList hzlen]
      exact (congrFun hT.2 _).trans
        (Bool.eq_iff_iff.2 (Language.slice_eq_true_iff.trans (hg_iff _)))
    · obtain rfl := Nat.pow_right_injective le_rfl hm'
      exact (funext fun y =>
        (List.take_of_length_le List.length_ofFn.le ▸
          hall (List.ofFn y) (BitString.mem_enumList.2 List.length_ofFn)).trans
        (Bool.eq_iff_iff.2 ((hg_iff _).symm.trans Language.slice_eq_true_iff.symm)) :
        MCSP.tableFunction m T = L.slice m).symm ▸ hmC
  · simp only [Set.mem_ofPred_eq, encBits_apply, decider, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨m, hlen, _⟩ => (hm ⟨m, hlen⟩).elim, fun ⟨⟨_, hlen⟩, _⟩ => (hm ⟨_, hlen⟩).elim⟩

/-- Shared uniform succinct tableau decoder builder: given a multi-tape machine `tm` and
polynomial-time prefix/length/time functions `(pref, nTab, TTab)`, constructs the decoder circuit
family `D u` with polynomial-time `clauseBits`, `labelBits`, and `code` certificates together with
the `clauseAt` decoding specification. -/
private theorem exists_succinctTableauDecoder {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State)
    {pref : List Bool → List Bool} {nTab TTab : List Bool → ℕ}
    (hpref_pt : ComputableInPolyTime pref encBits encBits)
    (hn_pt : ComputableInPolyTime nTab encBits encNat)
    (hT_pt : ComputableInPolyTime TTab encBits encNat)
    (hpref_le : ∀ u, (pref u).length ≤ nTab u) (hn_lt_T : ∀ u, nTab u < 2 * TTab u) :
    ∃ D : ∀ u, Circuit signature (Tableau.clauseBits k State (TTab u))
        (3 * (Tableau.labelBits k State (TTab u) + 1)),
      ComputableInPolyTime (fun u => Tableau.clauseBits k State (TTab u)) encBits encUnary ∧
      ComputableInPolyTime (fun u => Tableau.labelBits k State (TTab u)) encBits encUnary ∧
      ComputableInPolyTime (fun u => (D u).code) encBits encCode ∧
      ∀ u idx, idx < 2 ^ Tableau.clauseBits k State (TTab u) →
        List.ofFn ((D u).eval interpretation fun i => idx.testBit i) =
          (Tableau.clauseAt tm (pref u) (nTab u) (TTab u) idx).flatMap
            (Tableau.Decoder.litBits (Tableau.labelBits k State (TTab u))) := by
  have hex (u : List Bool) :=
    Tableau.Decoder.exists_decoder tm (pref u) (hn_lt_T u) (hpref_le u)
  refine ⟨fun u => Classical.choose (hex u),
    by polytime [Tableau.clauseBits, Tableau.colBits, Tableau.timeBits],
    by polytime [Tableau.labelBits, Tableau.colBits, Tableau.timeBits],
    ((MIP.computableInPolyTime_decoderCode tm).comp
      (hpref_pt.prod (hn_pt.prod hT_pt))).of_enc_eq fun u =>
        congrArg encCode (Classical.choose_spec (hex u)).1,
    fun u => (Classical.choose_spec (hex u)).2.2⟩

/-! ### 1. Forward direction, Case 1: `EXP ⊄ P/poly` yields a `P/1`-constructive property -/

section ExpBranch

/-- **`EXP ⊄ P/poly` yields a `P/1`-constructive, non-large property useful against `P/poly`.**
Using `BoundedHalting ∈ E` (complete for `EXP`), pick a strictly increasing sequence of hard
lengths `nSeq d` where `BoundedHalting.slice (nSeq d)` requires more than `(nSeq d) ^ d` De Morgan
gates. The singleton property `{BoundedHalting.slice n}` on `n = nSeq d` (and `∅` elsewhere) is
infinitely often nonempty, useful against `P/poly`, decided in polynomial time with a single bit of
advice, and unconditionally not large (`|C n| ≤ 1`). -/
theorem exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn
    (hEXP : ¬ (Complexity.EXP encBits ⊆ PPolyOn encBits)) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in atTop, (C n).Nonempty) ∧
      IsUseful PPoly C ∧
      (truthTableLanguage C : Set (List Bool)) ∈ Complexity.PWithAdvice (fun _ => 1) ∧
      ¬ IsLarge C := by
  classical
  let L_bh : Language Bool := BoundedHalting
  have hex (d M : ℕ) : ∃ n, M ≤ n ∧ n ^ d < complexity interpretation (single (L_bh.slice n)) := by
    by_contra! hall
    exact hEXP fun _ hA => (BoundedHalting.polyTimeHard_EXP _ _ hA).mem_PPolyOn <|
      mem_PPolyOn_encBits_iff.2 <| PolynomiallyBounded.mono_of_le
        (g := fun n => ((Finset.range M).sup fun m => 2 ^ m * (2 * m + 3) + 1) + n ^ d)
        (by fun_prop) fun n => if hn : M ≤ n then (hall n hn).trans (Nat.le_add_left _ _)
          else ((complexity_le_two_pow_mul_add_one _).trans (Finset.le_sup
            (f := fun m => 2 ^ m * (2 * m + 3) + 1) (Finset.mem_range.2 (by omega)))).trans
            (Nat.le_add_right _ _)
  let nSeq : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0))
    fun d prev => Classical.choose (hex (d + 1) (prev + 1))
  have hmono : StrictMono nSeq := strictMono_nat_of_lt_succ fun d =>
    Nat.lt_of_succ_le (Classical.choose_spec (hex (d + 1) (nSeq d + 1))).1
  exact ⟨fun n => {f | (∃ d, n = nSeq d) ∧ f = L_bh.slice n},
    frequently_atTop.2 fun N => ⟨nSeq N, hmono.id_le N, L_bh.slice (nSeq N), ⟨N, rfl⟩, rfl⟩,
    isUseful_PPoly_of_strictMono_pow_lt hmono (fun _ ⟨_, h, _⟩ => h) fun d _ ⟨_, hf⟩ =>
      hf ▸ by cases d <;> exact (Classical.choose_spec (hex _ _)).2,
    truthTableLanguage_singletonSchedule_mem_PWithAdvice_one BoundedHalting.mem_E nSeq,
    not_isLarge_singletonSchedule L_bh nSeq⟩

end ExpBranch

/-! ### 2. Forward direction, Case 2: `EXP ⊆ P/poly ∧ NEXP ⊄ P/poly` yields `P/O(log N)` -/

section NexpBranch

/-- Coordinate substitution padding `r`-bit inputs to `m` bits with trailing `false` bits. -/
private def padSubst (r m : ℕ) : Fin m → Fin r ⊕ Bool :=
  fun i => if hi : i.val < r then .inl ⟨i.val, hi⟩ else .inr false

/-- Restrict a Boolean function on `m` bits to `r` bits by padding trailing bits with `false`. -/
private def restrictPad (r : ℕ) {m : ℕ} (f : BooleanFunction m) : BooleanFunction r :=
  fun y => f (substitute (padSubst r m) y)

/-- Evaluate a single 3-literal clause decoded by `code` at clause address `idx` against a truth
table `T` on `m ≥ r` bits, padding each `r`-bit variable address with `m - r` trailing `false` bits
so it matches `restrictPad`. -/
private def clauseSatPad (code : CircuitCode) (r m : ℕ) (T idx : List Bool) : Bool :=
  let out := evalCircuitOutputs code idx
  let litSat (j : ℕ) : Bool :=
    let off := j * (r + 1)
    let addr := (out.drop off).take r ++ List.replicate (m - r) false
    let sign := out.getD (off + r) false
    MCSP.tableValue T addr == sign
  litSat 0 || litSat 1 || litSat 2

private theorem clauseSatPad_ofFn_iff {q r m : ℕ} (hrm : r ≤ m)
    (D : Circuit signature q (3 * (r + 1))) (T : List Bool) (idx : BitString q) :
    clauseSatPad D.code r m T (List.ofFn idx) = true ↔
      (SuccinctVerifier.clause D idx).eval (restrictPad r (MCSP.tableFunction m T)) = true := by
  set out := List.ofFn (D.eval interpretation idx)
  have hlit (j : Fin 3) :
      (MCSP.tableValue T ((out.drop (j.val * (r + 1))).take r ++ List.replicate (m - r) false) ==
        out.getD (j.val * (r + 1) + r) false) = true ↔
      restrictPad r (MCSP.tableFunction m T)
        (fun i => D.eval interpretation idx (SuccinctVerifier.addressWire r j i)) =
        D.eval interpretation idx (SuccinctVerifier.signWire r j) := by
    have hlt : j.val * (r + 1) + r < 3 * (r + 1) := (SuccinctVerifier.signWire r j).isLt
    rw [beq_iff_eq, show (out.drop (j.val * (r + 1))).take r ++ List.replicate (m - r) false =
      List.ofFn (substitute (padSubst r m) fun i =>
        D.eval interpretation idx (SuccinctVerifier.addressWire r j i)) from
      List.ext_getElem (by grind) fun k _ _ => by
        by_cases hk : k < r
        · rw [List.getElem_append_left (by grind)]
          simp only [out, List.getElem_take, List.getElem_drop, List.getElem_ofFn, substitute,
            padSubst, hk, ↓reduceDIte, Sum.elim_inl, SuccinctVerifier.addressWire]
        · rw [List.getElem_append_right (by grind)]
          simp only [List.getElem_replicate, List.getElem_ofFn, substitute, padSubst, hk,
            ↓reduceDIte, Sum.elim_inr, id_eq],
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hlt, Option.getD_some]
    rfl
  rw [SuccinctVerifier.eval_clause_eq_true_iff, clauseSatPad, evalCircuitOutputs_code,
    Bool.or_eq_true, Bool.or_eq_true, hlit ⟨0, by decide⟩, hlit ⟨1, by decide⟩, hlit ⟨2, by decide⟩]
  simp only [Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
  tauto

/-- Shared polynomial-time certificate for checking all clauses of a decoded succinct 3-CNF against
a padded truth table `p.2` when clause indices are capped at `Nat.log 2 p.2.length + 2`. -/
private theorem computableInPolyTime_all_clauseSatPad
    {x : List Bool × List Bool → List Bool} {q r m : List Bool → ℕ}
    {D : ∀ u, Circuit signature (q u) (3 * (r u + 1))}
    (hx : ComputableInPolyTime x (encProd encBits encBits) encBits)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hm : ComputableInPolyTime m encBits encUnary)
    (hD : ComputableInPolyTime (fun u => (D u).code) encBits encCode) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (BitString.enumList (min (q (x p)) (Nat.log 2 p.2.length + 2))).all
          (clauseSatPad (D (x p)).code (r (x p)) (m (x p)) p.2))
      (encProd encBits encBits) encBool := by
  let encP := encProd encBits encBits
  refine allWithInput (bitsEnumList_of_polyBounded (by polytime)
    ⟨fun L => 4 * (L + 1), by fun_prop, fun p => ?_⟩) ?_
  · dsimp only
    have hTle : p.2.length ≤ (encProd encBits encBits p).length := by enc_len
    have hlog := (Nat.pow_le_pow_right two_pos (Nat.log_mono_right
      (Nat.le_succ p.2.length))).trans (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
    have hmin := (Nat.pow_le_pow_right two_pos
      (min_le_right (q (x p)) (Nat.log 2 p.2.length + 2))).trans_eq (pow_add 2 _ 2)
    omega
  · have hD' : ComputableInPolyTime (fun q_in : (List Bool × List Bool) × List Bool =>
        (D (x q_in.1)).code) (encProd encP encBits) encCode := by polytime
    polytime [clauseSatPad]

/-- **Meyer's small-witness failure for succinct 3-CNF `NEXP` verifiers**
([Williams2016, Section 3]): under `EXP ⊆ P/poly`, any language `A ∉ P/poly` with a uniform
polynomial-time succinct 3-CNF decoder `(q, r, D)` has arbitrarily large instances `x ∈ A`
whose padded satisfying witnesses `f : BooleanFunction (max (r x) x.length)` require circuit
complexity exceeding `max (r x) x.length ^ d`. -/
private theorem exists_hard_witness_of_EXP_subset_PPolyOn
    (hEXP : Complexity.EXP encBits ⊆ PPolyOn encBits)
    {A : Set (List Bool)} (hA_not : A ∉ PPolyOn encBits)
    {q r : List Bool → ℕ} (D : ∀ x, Circuit signature (q x) (3 * (r x + 1)))
    (hq_pt : ComputableInPolyTime q encBits encUnary)
    (hr_pt : ComputableInPolyTime r encBits encUnary)
    (hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits encCode)
    (hA_sat : ∀ x, x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable)
    (d M : ℕ) :
    ∃ x ∈ A, M ≤ max (r x) x.length ∧ ∀ f : BooleanFunction (max (r x) x.length),
      (SuccinctVerifier.toCNF (D x)).eval (restrictPad (r x) f) = true →
        max (r x) x.length ^ d < complexity interpretation (single f) := by
  by_contra! hall
  obtain ⟨c_r, d_r, hcr⟩ := (unary_max' hr_pt length_bits).polyBounded.exists_le
  let s_poly : Polynomial ℕ :=
    (Polynomial.C c_r * (Polynomial.X + 1) ^ d_r) ^ d + Polynomial.C (2 ^ M * (2 * M + 3) + 3)
  have hA_eq : A = AlgorithmsToLowerBounds.smallWitnessLanguage D
      (fun x => s_poly.eval x.length) := Set.ext fun x => ⟨fun hxA => by
    have ⟨f₀, hf₀, hcomp⟩ : ∃ f₀ : BooleanFunction (r x),
        (SuccinctVerifier.toCNF (D x)).eval f₀ = true ∧
        complexity interpretation (single f₀) ≤ s_poly.eval x.length := by
      simp only [s_poly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      by_cases hM : M ≤ max (r x) x.length
      · obtain ⟨f, hf_sat, hf_le⟩ := hall x hxA hM
        exact ⟨restrictPad (r x) f, hf_sat, (complexity_substitute_le _ f).trans <|
          (Nat.add_le_add_right (hf_le.trans (Nat.pow_le_pow_left
            (by simpa only [encBits_apply] using hcr x) d)) 2).trans (by omega)⟩
      · obtain ⟨f₀, hf₀⟩ := (hA_sat x).1 hxA
        have : r x < M := by grind
        exact ⟨f₀, hf₀, (complexity_le_two_pow_mul_add_one f₀).trans <|
          (show _ ≤ 2 ^ M * (2 * M + 3) + 1 by gcongr).trans (by omega)⟩
    obtain ⟨W, hWc, hWs⟩ := complexity_le_iff.1 hcomp
    exact ⟨W, hWs, (funext (Circuit.computes_single_iff.1 hWc)).symm ▸ hf₀⟩,
    fun ⟨_, _, hW⟩ => (hA_sat x).2 ⟨_, hW⟩⟩
  exact hA_not (hEXP <| (EXP_eq_SigmaP_two_of_EXP_subset_PPoly fun _ hL =>
    mem_PPolyOn_encBits_iff.1 (hEXP hL)).symm ▸ hA_eq ▸
      smallWitnessLanguage_mem_SigmaP_two hq_pt hr_pt (by polytime) hD_pt)

/-- **`NEXP ⊄ P/poly` yields a `P/O(log N)`-constructive property useful against `P/poly`**
(forward direction of [Williams2016, Theorem 1.1] for `P/poly`, establishing the stronger
`NaturalProof.IsUseful` `a.e.`-exclusion convention of Footnote 10).
If `EXP ⊄ P/poly`, `exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn` already gives a
`P/1`-constructive property. Otherwise `EXP ⊆ P/poly`, so Karp–Lipton–Meyer gives
`Σ₂^P = EXP ⊆ P/poly`; any `A ∈ NEXP \ P/poly` therefore lacks polynomial-size witness circuits
for its uniform succinct 3-CNF tableau decoder `(q, r, D)`, and hardwiring a strictly increasing
sequence of hard instances `xSeq d ∈ A` into `3 (⌊log₂ N⌋ + 1)` bits of advice produces a
`P/O(log N)`-constructive property useful against `P/poly`. -/
theorem exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn
    (hNEXP : ¬ (Complexity.NEXP encBits ⊆ PPolyOn encBits)) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in atTop, (C n).Nonempty) ∧
      IsUseful PPoly C ∧
      ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
        Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) := by
  classical
  by_cases hEXP : Complexity.EXP encBits ⊆ PPolyOn encBits
  · obtain ⟨A, hA_nexp, hA_not⟩ := Set.not_subset.1 hNEXP
    obtain ⟨k, State, hF, hDec, tm, n_tab, T_tab, hn_pt, hT_pt, -, hmem⟩ :=
      MIP.exists_succinctCNF_of_mem_NEXP hA_nexp
    obtain ⟨D, hq_pt, hr_pt, hD_pt, hD_spec⟩ :=
      @exists_succinctTableauDecoder k State hF hDec tm delimit n_tab T_tab
        (by polytime) hn_pt hT_pt (fun x => (hmem x).1) (fun x => (hmem x).2.1)
    let q : List Bool → ℕ := fun x => @Tableau.clauseBits k State hF (T_tab x)
    let r : List Bool → ℕ := fun x => @Tableau.labelBits k State hF (T_tab x)
    let r' : List Bool → ℕ := fun x => max (r x) x.length
    have hr'_pt : ComputableInPolyTime r' encBits encUnary := unary_max' hr_pt length_bits
    have hqr' (x : List Bool) : q x ≤ r' x + 2 := by grind [Tableau.clauseBits, Tableau.labelBits]
    have hA_sat (x : List Bool) := ((hmem x).2.2).trans
      ((@MIP.satisfiable_toCNF_iff_succinctCNF k State hF hDec tm (delimit x) (n_tab x)
        (T_tab x) (hmem x).2.1 (hmem x).1 (D x) (hD_spec x)).symm)
    have hhard := exists_hard_witness_of_EXP_subset_PPolyOn hEXP hA_not D hq_pt hr_pt hD_pt hA_sat
    let xSeq : ℕ → List Bool := Nat.rec (Classical.choose (hhard 0 0))
      fun d prev => Classical.choose (hhard (d + 1) (r' prev + 1))
    have hxSeq_spec (d : ℕ) : xSeq d ∈ A ∧ ∀ f : BooleanFunction (r' (xSeq d)),
        (SuccinctVerifier.toCNF (D (xSeq d))).eval (restrictPad (r (xSeq d)) f) = true →
          r' (xSeq d) ^ d < complexity interpretation (single f) := by
      cases d <;> exact (Classical.choose_spec (hhard _ _)).elim fun h1 h2 => ⟨h1, h2.2⟩
    have hxSeq_mono : StrictMono (fun d => r' (xSeq d)) := strictMono_nat_of_lt_succ fun d =>
      Nat.lt_of_succ_le (Classical.choose_spec (hhard (d + 1) (r' (xSeq d) + 1))).2.1
    let C : ∀ m, Set (BooleanFunction m) := fun m =>
      {f | ∃ d, ∃ h : m = r' (xSeq d),
        (SuccinctVerifier.toCNF (D (xSeq d))).eval (restrictPad (r (xSeq d)) (h ▸ f)) = true}
    have hC_at (d : ℕ) (f : BooleanFunction (r' (xSeq d))) :
        f ∈ C (r' (xSeq d)) ↔
          (SuccinctVerifier.toCNF (D (xSeq d))).eval (restrictPad (r (xSeq d)) f) = true :=
      ⟨fun ⟨_, hd', hf⟩ => match hxSeq_mono.injective hd' with | rfl => hf, fun hf => ⟨d, rfl, hf⟩⟩
    let advLen : ℕ → ℕ := fun N => 3 * (Nat.log 2 N + 1)
    let adv : ℕ → List Bool := Function.extend (fun d => 2 ^ r' (xSeq d))
      (fun d => true :: (delimit (xSeq d) ++
        List.replicate (advLen (2 ^ r' (xSeq d)) - (true :: delimit (xSeq d)).length) false))
      (fun N => List.replicate (advLen N) false)
    have hadv_at (d : ℕ) : adv (2 ^ r' (xSeq d)) = _ :=
      ((Nat.pow_right_injective le_rfl).comp hxSeq_mono.injective).extend_apply _ _ d
    let decider : List Bool × List Bool → Bool := fun p =>
      let x := undelimit p.1.tail
      p.1.getD 0 false && decide (p.2.length = 2 ^ r' x) &&
        (BitString.enumList (min (q x) (Nat.log 2 p.2.length + 2))).all
          (clauseSatPad (D x).code (r x) (r' x) p.2)
    have hx_pt : ComputableInPolyTime (fun p : List Bool × List Bool => undelimit p.1.tail)
        (encProd encBits encBits) encBits := by polytime
    have hdec_pt : ComputableInPolyTime decider (encProd encBits encBits) encBool :=
      bool_and' (bool_and' (by polytime)
        (decide_eq' (unary_to_binary.comp (length_bits.comp (snd encBits encBits)))
          (binary_two_pow.comp (hr'_pt.comp hx_pt))))
        (computableInPolyTime_all_clauseSatPad hx_pt hq_pt hr_pt hr'_pt hD_pt)
    refine ⟨C, frequently_atTop.2 fun M => ?_,
      isUseful_PPoly_of_strictMono_pow_lt hxSeq_mono (fun _ ⟨_, d, h, _⟩ => ⟨d, h⟩)
        (fun d f hf => (hxSeq_spec d).2 f ((hC_at d f).1 hf)),
      3, adv, fun N => ?_, {p | decider p = true}, ⟨decider, hdec_pt, fun _ => Iff.rfl⟩,
      fun T => ?_⟩
    · obtain ⟨f₀, hf₀⟩ := (hA_sat (xSeq M)).1 (hxSeq_spec M).1
      exact ⟨r' (xSeq M), hxSeq_mono.id_le M,
        fun z => f₀ fun i => z (Fin.castLE (le_max_left _ _) i),
        (hC_at M _).2 ((funext fun _ => congrArg f₀ <| funext fun i => by
          simp only [substitute, padSubst, r, Fin.val_castLE, Fin.is_lt, ↓reduceDIte,
            Sum.elim_inl, Fin.eta] : restrictPad (r (xSeq M))
            (fun z => f₀ fun i => z (Fin.castLE (le_max_left _ _) i)) = f₀).symm ▸ hf₀)⟩
    · by_cases hex : ∃ d, 2 ^ r' (xSeq d) = N
      · obtain ⟨d, rfl⟩ := hex
        have : (xSeq d).length ≤ r' (xSeq d) := le_max_right _ _
        simp only [hadv_at d, List.length_cons, List.length_append, length_delimit,
          List.length_replicate, advLen, Nat.log_pow one_lt_two]
        omega
      · simp [adv, advLen, Function.extend_apply' _ _ _ hex]
    · by_cases hex : ∃ d, 2 ^ r' (xSeq d) = T.length
      · obtain ⟨d, hd⟩ := hex
        refine Iff.trans
          ((by rw [MCSP.ofFn_truthTable_tableFunction hd.symm] :
              List.ofFn _ ∈ truthTableLanguage C ↔ T ∈ truthTableLanguage C).symm.trans
            (ofFn_mem_truthTableLanguage.trans (by rw [Equiv.symm_apply_apply]))) ?_
        simp only [Set.mem_ofPred_eq, encBits_apply, decider]
        rw [hC_at d, SuccinctVerifier.eval_toCNF_eq_true_iff, ← hd, hadv_at d, List.tail_cons,
          undelimit_delimit_append, List.getD_cons_zero, decide_eq_true rfl, Bool.true_and,
          Bool.true_and, Nat.log_pow one_lt_two, min_eq_left (hqr' (xSeq d)), List.all_eq_true]
        refine ⟨fun h z hz => ?_, fun h idx => (clauseSatPad_ofFn_iff (le_max_left _ _) _ _ _).1
          (h _ (BitString.mem_enumList.2 List.length_ofFn))⟩
        rw [← BitString.ofFn_ofList (BitString.mem_enumList.1 hz),
          clauseSatPad_ofFn_iff (le_max_left _ _)]
        exact h _
      · simp only [Set.mem_ofPred_eq, encBits_apply, decider,
          show (adv T.length).getD 0 false = false by
            simp only [adv, advLen, Function.extend_apply' _ _ _ hex, List.getD_eq_getElem?_getD,
              List.getElem?_replicate, Nat.mul_pos (by decide : 0 < 3) (Nat.succ_pos _),
              ↓reduceIte, Option.getD_some],
          Bool.false_and, Bool.false_eq_true, iff_false]
        exact fun ⟨_, hm, d, hd', _⟩ => hex ⟨d, hd' ▸ hm.symm⟩
  · obtain ⟨C, hne, huseful, hcons, -⟩ :=
      exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn hEXP
    exact ⟨C, hne, huseful, 1, PWithAdvice.mono (by polytime) (fun _ => by omega) hcons⟩

end NexpBranch

/-! ### 3. Converse direction: useful `P/O(log N)`-constructive property implies `NEXP ⊄ P/poly` -/

section Converse

/-- **Any non-trivial `P/O(log N)`-constructive property useful against `P/poly` implies
`NEXP ⊄ P/poly`** (converse direction of [Williams2016, Theorem 1.1] for `P/poly`, taking the
stronger `a.e.`-exclusion hypothesis `NaturalProof.IsUseful PPoly C` of Footnote 10).
Compiles the truth-table verifier `V_C` into a uniform succinct tableau 3-CNF family on inputs of
length `2 ^ (m + 1)` placing `frame (advice (2 ^ m))` in the first half and the truth table `T` in
the second half. Under `NEXP ⊆ P/poly`, the Impagliazzo–Kabanets–Wigderson Easy-Witness Lemma
(`EasyWitness.easyWitness_of_NEXP_subset_PPoly`) gives a polynomial-size circuit for some satisfying
tableau assignment `σ`, and coordinate substitution along `inputLabel (2 ^ m + k)` recovers a
polynomial-size circuit for an accepted function `f_T ∈ C m`, contradicting `IsUseful PPoly C`. -/
theorem not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log
    {C : ∀ n, Set (BooleanFunction n)}
    (hne : ∃ᶠ n in atTop, (C n).Nonempty)
    (huseful : IsUseful PPoly C)
    {c : ℕ}
    (hcons : (truthTableLanguage C : Set (List Bool)) ∈
      Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) :
    ¬ (Complexity.NEXP encBits ⊆ PPolyOn encBits) := by
  classical
  intro hNEXP
  obtain ⟨adv, hadv_len, A_C, ⟨V_C, hVC, hVCA⟩, hmem_C⟩ := hcons
  let checkWord : List Bool → Bool := fun y => V_C (undelimit y, y.drop (y.length / 2))
  obtain ⟨d_tm, _, hcheck_deg⟩ :=
    (by polytime [checkWord] : ComputableInPolyTime checkWord encBits encBool).exists_degree
  obtain ⟨C_tm, ⟨k_tm, State, hfin, tm, htm⟩, -⟩ := hcheck_deg.inO
  have : Fintype State := Fintype.ofFinite State
  let prefOf : List Bool → List Bool := fun u => delimit (dropDelimited u)
  let nTab : List Bool → ℕ := fun u => max (2 ^ ((undelimit u).length + 1)) (prefOf u).length
  let TTab : List Bool → ℕ := fun u => max (C_tm * ((nTab u + 1) ^ d_tm + 1)) (nTab u + 1)
  have hpref_pt : ComputableInPolyTime prefOf encBits encBits := by polytime [prefOf]
  have hn_pt : ComputableInPolyTime nTab encBits encNat := binary_max' (by polytime) (by polytime)
  have hn_lt_T (u : List Bool) : nTab u < 2 * TTab u :=
    (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ two_pos))
  obtain ⟨D, hq_pt, hr_pt, hD_pt, hD_spec⟩ :=
    exists_succinctTableauDecoder tm hpref_pt hn_pt
      (binary_max' (by polytime) (by polytime)) (fun _ => le_max_right _ _) hn_lt_T
  obtain ⟨cW, hs⟩ := EasyWitness.succinctDecoderWitness_of_NEXP_subset_PPoly
    (fun L hL => mem_PPolyOn_encBits_iff.1 (hNEXP hL)) D hq_pt hr_pt hD_pt
  obtain ⟨m, ⟨f₀, hf₀⟩, hsmall, hhard⟩ := (hne.and_eventually
    ((by fun_prop : PolynomiallyBounded fun m => 2 * (c * (m + 1)) + 1).eventually_lt_two_pow.and
      (isUseful_PPoly_iff.1 huseful (fun m => cW * (2 * m + 1 + c * (m + 1) + 1) ^ cW + 2)
        (by fun_prop)))).exists
  let u : List Bool := delimit (List.replicate m true) ++ adv (2 ^ m)
  have hα_u : dropDelimited u = adv (2 ^ m) := dropDelimited_delimit_append _ _
  have hα_len : (adv (2 ^ m)).length = c * (m + 1) := by simp [hadv_len, Nat.log_pow]
  have hu_len : u.length = 2 * m + 1 + c * (m + 1) := by simp [u, length_delimit, hα_len]
  have hpu : (prefOf u).length ≤ 2 ^ m := (length_delimit _).trans_le (hα_u ▸ hα_len ▸ hsmall.le)
  have hn_u : nTab u = 2 * 2 ^ m := by
    simp [nTab, u, pow_succ', max_eq_left (hpu.trans (Nat.le_mul_of_pos_left _ two_pos))]
  have hrun {w : List Bool} (hw : w.length = nTab u) :
      (tm.runFrom (tm.initCfg w) (TTab u)).output = [checkWord w] :=
    ((htm w).runFrom_of_le (J := TTab u)
      (by simpa only [encBits_apply, hw] using le_max_left (C_tm * ((nTab u + 1) ^ d_tm + 1)) _)).2
  obtain ⟨σ, hσ_sat, hσ_comp⟩ := hs u <| by
    rw [MIP.satisfiable_toCNF_iff_succinctCNF tm (hn_lt_T u) (le_max_right _ _) (D u) (hD_spec u),
      Tableau.satisfiable_succinctCNF_iff tm (hn_lt_T u) (le_max_right _ _)]
    let T₀ : List Bool := List.ofFn (MCSP.truthTable m f₀)
    let left₀ : List Bool := prefOf u ++ List.replicate (2 ^ m - (prefOf u).length) false
    have hleft : left₀.length = 2 ^ m := by simp [left₀, hpu]
    have hy₀ : (left₀ ++ T₀).length = nTab u := by simp [hleft, T₀, hn_u, two_mul]
    refine ⟨left₀ ++ T₀, hy₀, by simp [left₀, List.append_assoc], ?_⟩
    rw [hrun hy₀, OutView.ofList, show checkWord (left₀ ++ T₀) = true from (hVCA _).1 <| by
      rw [hy₀, hn_u, Nat.mul_div_right _ two_pos, ← hleft, List.drop_left]
      simpa [left₀, List.append_assoc, prefOf, hα_u, T₀] using
        (hmem_C T₀).1 (ofFn_mem_truthTableLanguage.2 (Equiv.symm_apply_apply _ _ ▸ hf₀))]
  let τ (w : ℕ) := σ fun i => (Tableau.wireLabel k_tm State (nTab u) (TTab u) w).testBit i.val
  obtain ⟨hτo, hτx, hτφ⟩ := (eval_tseitinSatCNF_eq_true_iff _ _ _ _ _).1 <|
    Tableau.eval_tseitinSatCNF_comp_wireLabel tm (hn_lt_T u) (le_max_right _ _)
      (MIP.eval_succinctCNF_of_eval_toCNF tm (hn_lt_T u) (le_max_right _ _) _ (hD_spec u) hσ_sat)
  set y : List Bool := List.ofFn fun i : Fin (nTab u) => τ i.val
  have hT_len : (y.drop (2 ^ m)).length = 2 ^ m := by simp [y, hn_u, two_mul]
  obtain ⟨m', hm', hf'⟩ : y.drop (2 ^ m) ∈ truthTableLanguage C := (hmem_C _).2 <| (hVCA _).2 <| by
    have hcheck : checkWord y = true := OutView.one.inj <|
      (hrun List.length_ofFn ▸ decide_eq_true_iff.1 (
        (List.length_ofFn ▸ Tableau.evalOutput_gates tm (x := y) (T := TTab u)
          (by simp only [y, List.length_ofFn, hn_lt_T u])) ▸
        ((eval_tseitinCNF_eq_true_iff_evalCode (Tableau.isCodeFrom_gates tm _ _) τ).1 hτφ _
          (by simpa only [Tableau.gates, List.length_map, List.length_range] using
            Tableau.outWire_lt (k := k_tm) (State := State) (nTab u) (TTab u))).symm.trans hτo) :
        OutView.ofList [checkWord y] = .one true)
    have hunf : undelimit y = adv (2 ^ m) := by
      rw [← List.take_append_drop (prefOf u).length y,
        show y.take (prefOf u).length = prefOf u from List.ext_getElem
          (by simp only [List.length_take, y, List.length_ofFn, nTab,
            Nat.min_eq_left (le_max_right _ _)])
          fun i _ h₂ => by simpa only [List.getElem_take, y, List.getElem_ofFn] using hτx i h₂]
      simp [prefOf, hα_u]
    have hy2 : y.length / 2 = 2 ^ m := by simp [y, hn_u]
    simpa only [encBits_apply, hT_len, ← hunf, checkWord, hy2] using hcheck
  obtain rfl := Nat.pow_right_injective le_rfl (hT_len.symm.trans hm')
  let ρ : Fin (Tableau.labelBits k_tm State (TTab u)) → Fin m ⊕ Bool := fun j =>
    match j.val with
    | 0 => .inr true | 1 => .inr false
    | j' + 2 => if hj : j' < m then .inl ⟨j', hj⟩ else .inr (decide (j' = m))
  have hf_eq : (MCSP.truthTable m).symm
      (fun i => (y.drop (2 ^ m))[i.val]'(i.isLt.trans_eq hm'.symm)) =
      fun z => σ (substitute ρ z) := funext fun z => by
    have hk : (BitString.equivFin m z).val < 2 ^ m := (BitString.equivFin m z).isLt
    simp only [truthTable_symm_apply, List.getElem_drop, y, List.getElem_ofFn, τ,
      Tableau.wireLabel_of_lt (hn_u.symm ▸ (two_mul (2 ^ m : ℕ)).symm ▸
        Nat.add_lt_add_left hk (2 ^ m)), Tableau.inputLabel]
    set a := 2 ^ m + (BitString.equivFin m z).val
    refine congrArg σ <| funext fun j => ?_
    dsimp only [substitute, ρ]
    rcases hj : j.val with _ | _ | j'
    · simp [Nat.testBit_zero, show (1 + 4 * a) % 2 = 1 by omega]
    · simp [Nat.testBit_succ, Nat.testBit_zero, show (1 + 4 * a) / 2 % 2 = 0 by omega]
    · rw [Nat.testBit_succ, Nat.testBit_succ, show (1 + 4 * a) / 2 / 2 = a by omega]
      rcases lt_trichotomy j' m with hlt | rfl | hgt
      · simp [hlt, a, Nat.testBit_two_pow_add_gt hlt, BitString.testBit_equivFin z ⟨j', hlt⟩]
      · simp [a, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk]
      · have ha : a < 2 ^ j' := (Nat.add_lt_add_left hk _).trans_le <|
          ((two_mul (2 ^ m : ℕ)).symm.trans (pow_succ' 2 m).symm) ▸
            Nat.pow_le_pow_right two_pos hgt
        simp [not_lt.2 hgt.le, ne_of_gt hgt, Nat.testBit_lt_two_pow ha]
  exact (hhard _ hf').not_ge <| hf_eq ▸ (complexity_substitute_le ρ σ).trans <| by
    simpa only [← hu_len] using Nat.add_le_add_right hσ_comp 2

end Converse

/-! ### 4. Headline equivalence and necessity of avoiding largeness -/

/-- **Williams's characterization of `NEXP ⊄ P/poly` via constructive useful properties**
[Williams2016, Theorem 1.1] (`arXiv:1212.1891v3`, pp. 2, 11, 16; instantiated at De Morgan
`P/poly`): `NEXP` escapes `P/poly` if and only if there exists an infinitely-often nonempty
property `C : ∀ n, Set (BooleanFunction n)` that is useful against `P/poly`
(`NaturalProof.IsUseful PPoly C`, the `a.e.`-exclusion convention of Footnote 10, equivalent to
`i.o.`-usefulness inside this existential characterization) and `P/O(log N)`-constructive (decided
in polynomial time in the truth-table length `N = 2 ^ n` with `c (⌊log₂ N⌋ + 1)` bits of advice). -/
theorem not_NEXP_subset_PPolyOn_iff_exists_useful_PWithAdvice_log :
    ¬ (Complexity.NEXP encBits ⊆ PPolyOn encBits) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful PPoly C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  ⟨exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn,
    fun ⟨_, hne, huseful, _, hcons⟩ =>
      not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log hne huseful hcons⟩

/-- **Necessity of avoiding largeness** (keyed-family form, combining [Williams2016] with
[RazborovRudich1997]): if an exponentially secure keyed family of polynomial-size Boolean functions
exists, then no `P/O(log N)`-constructive property useful against `P/poly` is large (or
`P/poly`-natural). -/
theorem not_isLarge_of_useful_PWithAdvice_log
    {Key : ℕ → Type*} [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    {F : ∀ n, Key n → BooleanFunction n} {s : ℕ → ℕ}
    (hs : PolynomiallyBounded s)
    (hF : ∀ n key, complexity interpretation (single (F n key)) ≤ s n)
    (hsecure : Crypto.PRG.IsExponentiallySecure F)
    {C : ∀ n, Set (BooleanFunction n)} (huseful : IsUseful PPoly C) {c : ℕ}
    (hcons : (truthTableLanguage C : Set (List Bool)) ∈
      Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) :
    ¬ IsLarge C ∧ ¬ IsNatural PPoly C :=
  ⟨fun hlarge => not_isUseful_PPoly_of_isNatural hs hF hsecure
      ⟨C, fun _ => le_rfl, hlarge, PWithAdvice_subset_PPoly (by fun_prop) hcons⟩ huseful,
    fun hnat => not_isUseful_PPoly_of_isNatural hs hF hsecure hnat huseful⟩

/-- **Necessity of avoiding largeness** (PRG form, combining [Williams2016] with
[RazborovRudich1997] and [GGM1986]): if a subexponentially secure family of length-doubling
generators of polynomial circuit size exists (`Crypto.PRG.IsSubexponentiallySecure G d`;
non-vacuous only for `2 ≤ d`, since `d ≤ 1` is unsatisfiable by
`Crypto.PRG.not_isSubexponentiallySecure_of_le_one`), then no `P/O(log N)`-constructive property
useful against `P/poly` is large (or `P/poly`-natural). -/
theorem not_isLarge_of_useful_PWithAdvice_log_of_generator
    {G : ∀ k, Crypto.PRG.Generator (BitString k) (BitString (2 * k))} {d : ℕ}
    (hsize : PolynomiallyBounded fun k => complexity interpretation ⇑(G k))
    (hG : Crypto.PRG.IsSubexponentiallySecure G d)
    {C : ∀ n, Set (BooleanFunction n)} (huseful : IsUseful PPoly C) {c : ℕ}
    (hcons : (truthTableLanguage C : Set (List Bool)) ∈
      Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) :
    ¬ IsLarge C ∧ ¬ IsNatural PPoly C :=
  ⟨fun hlarge => not_isUseful_PPoly_of_isNatural_of_generator hsize hG
      ⟨C, fun _ => le_rfl, hlarge, PWithAdvice_subset_PPoly (by fun_prop) hcons⟩ huseful,
    fun hnat => not_isUseful_PPoly_of_isNatural_of_generator hsize hG hnat huseful⟩

/-- **Constructivity and usefulness hold while largeness must fail**: under `NEXP ⊄ P/poly` and a
subexponentially secure polynomial-size length-doubling PRG
(`Crypto.PRG.IsSubexponentiallySecure G d`; non-vacuous only for `2 ≤ d` by
`Crypto.PRG.not_isSubexponentiallySecure_of_le_one`), there exists an infinitely-often nonempty
property `C` that is useful against `P/poly` and `P/O(log N)`-constructive (hence
`P/poly`-constructive), yet fails `IsLarge` and `IsNatural PPoly` [Williams2016],
[RazborovRudich1997]. -/
theorem exists_useful_constructive_not_isLarge_of_not_NEXP_subset_PPolyOn
    {G : ∀ k, Crypto.PRG.Generator (BitString k) (BitString (2 * k))} {d : ℕ}
    (hsize : PolynomiallyBounded fun k => complexity interpretation ⇑(G k))
    (hG : Crypto.PRG.IsSubexponentiallySecure G d)
    (hNEXP : ¬ (Complexity.NEXP encBits ⊆ PPolyOn encBits)) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in atTop, (C n).Nonempty) ∧
      IsUseful PPoly C ∧
      (∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
        Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) ∧
      truthTableLanguage C ∈ PPoly ∧
      ¬ IsLarge C ∧
      ¬ IsNatural PPoly C :=
  let ⟨C, hne, huseful, c, hcons⟩ := exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn hNEXP
  let ⟨hnotLarge, hnotNat⟩ :=
    not_isLarge_of_useful_PWithAdvice_log_of_generator hsize hG huseful hcons
  ⟨C, hne, huseful, ⟨c, hcons⟩, PWithAdvice_subset_PPoly (by fun_prop) hcons,
    hnotLarge, hnotNat⟩

end Cslib.Circuits.Boolean
