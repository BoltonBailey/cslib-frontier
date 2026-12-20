/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding.Certificate
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.PPoly.Closure
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Hardness Magnification for MCSP via Circuit-Min-Merge

Slightly superlinear circuit lower bounds for `MCSP[s]` (`Cslib.GapMCSP.yesSet s`) imply
`NP ⊄ P/poly` and `P ≠ NP` [McKay, Murray, and Williams, Lemma 3.1, Theorem 1.4 (third bullet),
and Section 5][McKayMurrayWilliams2019].

Assuming `NP ⊆ P/poly`, the polynomial-hierarchy language `CircuitMinMergeLanguage`
(`Cslib.MCSP.CircuitMinMergeLanguage`), adapted from `Circuit-Min-Merge` in
[McKayMurrayWilliams2019, Section 2.1], has polynomial-size circuits: given two subcube
circuit certificates `w₀` and `w₁` for the half-subcubes `p ++ [false]` and `p ++ [true]` of
`{0, 1} ^ n` (rather than `t` intervals), it selects the `Cslib.BitString.wordLt`-least valid
size-`≤ s` circuit certificate `w` of length `certLength n s` (rather than a minimum-size circuit)
that agrees with `w₀` on `p ++ [false]` and with `w₁` on `p ++ [true]`, together with a validity
bit. Following the `C = P/poly` case of the proof of Theorem 1.4 (Section 5) combined with Lemma
3.1's merge-tree idea, composing this merge circuit across the `2 ^ n` nodes of the full binary
tree of subcubes of `{0, 1} ^ n` (rather than a `d`-ary tree with `ℓ = s³`) produces a circuit of
size `2 ^ n · poly(n, s(n))` deciding the `2 ^ n`-bit slice of `GapMCSP.yesSet s`
(`Cslib.MCSP.exists_complexity_yesSet_le_of_NP_subset_PPoly`).

Taking the contrapositive magnifies `2 ^ n · poly(n, s(n))` circuit lower bounds for
`GapMCSP.yesSet s` to `NP ⊄ P/poly` (`Cslib.MCSP.not_NP_subset_PPoly_of_yesSet_hard`) and, via
`P ⊆ P/poly`, to `P ≠ NP` (`Cslib.MCSP.P_ne_NP_of_yesSet_hard`). Relative to
[McKayMurrayWilliams2019, Theorem 1.4, third bullet], the `NP ⊄ P/poly` magnification statements
incorporate four specializations:
1. decision `GapMCSP.yesSet s` (`MCSP[s]`) instead of `search-MCSP^A[s]`;
2. no oracle (`A = ∅`);
3. fan-in-2 De Morgan circuits counting all gates (`Cslib.Circuits.Circuit.size`);
4. a size-only lower bound, whereas the paper assumes no circuits of simultaneous size
   `N · poly(s)` and depth `poly(s)`.
Specializations (1) and (4) strengthen the lower-bound hypothesis (a decision lower bound implies a
search lower bound, and a size-only lower bound implies a combined size-and-depth lower bound),
while (2) and (3) fix parameters allowed by the source (`A ∈ PH`), making the Lean theorem a
special case.

## Main definitions

* `Cslib.MCSP.MergeHeader`, `Cslib.MCSP.MergeInput`: header and child-state input structures for
  `CircuitMinMergeLanguage`, with `enc_structure` encodings `Cslib.MCSP.encHeader` and
  `Cslib.MCSP.encMerge`.
* `Cslib.MCSP.agreesOnPoint`, `Cslib.MCSP.AgreesWithChildren`: child-agreement predicates on a
  subcube prefix `p` (tested via `List.isPrefixOf`).
* `Cslib.MCSP.IsMergedCert`, `Cslib.MCSP.IsMinMergedCert`: valid and lexicographically minimal
  merged certificates.
* `Cslib.MCSP.CircuitMinMergeLanguage`: the `Circuit-Min-Merge` decision problem, adapted to binary
  subcube merging of fixed-threshold certificates.
* `Cslib.MCSP.subcubeState`: the validity bit and least certificate of a subcube.
* `Cslib.MCSP.mergeVec`: the multi-output merge step read from slices of a language.

## Main results

* `Cslib.MCSP.mergeVec_eq_subcubeState`: one merge step maps the states of two half-subcubes to
  the state of their parent.
* `Cslib.MCSP.circuitMinMergeLanguage_mem_PPolyOn`: under `NP ⊆ P/poly`,
  `CircuitMinMergeLanguage ∈ PPolyOn encMerge`.
* `Cslib.MCSP.exists_complexity_yesSet_le_of_NP_subset_PPoly`: under `NP ⊆ P/poly`,
  `GapMCSP.yesSet s` has circuits of size `2 ^ n · c · (n + s n + 1) ^ c` on `2 ^ n`-bit truth
  tables (`[McKayMurrayWilliams2019, Lemma 3.1 and Section 5 (proof of Theorem 1.4, C = P/poly
  case)]`).
* `Cslib.MCSP.exists_complexity_yesSet_pow_le_of_NP_subset_PPoly`: specialization to polynomial
  schedules `s(n) = n ^ k`.
* `Cslib.MCSP.not_NP_subset_PPoly_of_yesSet_hard`,
  `Cslib.MCSP.not_NP_subset_PPoly_of_yesSet_pow_hard`: circuit lower bounds for `GapMCSP.yesSet`
  imply `NP ⊄ P/poly` (`[McKayMurrayWilliams2019, Theorem 1.4, third bullet]`, specialized to
  decision `MCSP[s]` without oracle and size-only De Morgan circuit lower bounds).
* `Cslib.MCSP.P_ne_NP_of_yesSet_hard`, `Cslib.MCSP.P_ne_NP_of_yesSet_pow_hard`: immediate
  corollaries concluding `P ≠ NP` via `P ⊆ P/poly`.

## References

* [D. McKay, C. D. Murray, R. R. Williams, *Weak Lower Bounds on Resource-Bounded Compression
  Imply Strong Separations of Complexity Classes*][McKayMurrayWilliams2019]
-/

@[expose] public section

namespace Cslib.MCSP

open Circuits Circuits.Boolean Turing.MultiTapeTM Complexity

/-! ### Lexicographic minimum on fixed-length bit lists -/

/-- Every nonempty property on bit lists of length `m` has a `BitString.wordLt`-least element. -/
private theorem exists_wordLt_min {m : ℕ} {P : List Bool → Prop}
    (h : ∃ w : List Bool, w.length = m ∧ P w) :
    ∃ w : List Bool, w.length = m ∧ P w ∧
      ∀ w' : List Bool, w'.length = m → P w' → BitString.wordLt w' w = false := by
  classical
  let S : Finset (Lex (BitString m)) := Finset.univ.filter fun x => P (List.ofFn (ofLex x))
  obtain ⟨w₀, hw₀, hPw₀⟩ := h
  have hS : S.Nonempty := ⟨toLex (BitString.ofList m w₀),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [BitString.ofFn_ofList hw₀] using hPw₀⟩⟩
  refine ⟨List.ofFn (ofLex (S.min' hS)), List.length_ofFn,
    (Finset.mem_filter.1 (Finset.min'_mem S hS)).2, fun w' hw' hPw' => ?_⟩
  have hle := Finset.min'_le S (toLex (BitString.ofList m w'))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [BitString.ofFn_ofList hw'] using hPw'⟩)
  rw [← BitString.ofFn_ofList hw', Bool.eq_false_iff, ne_eq, BitString.wordLt_ofFn_iff]
  exact not_lt_of_ge hle

/-! ### Subcubes and child-agreement predicates -/

private theorem isPrefixOf_eq_take_beq (p x : List Bool) :
    p.isPrefixOf x = (x.take p.length == p) := by
  rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take, beq_iff_eq, eq_comm]

private theorem isPrefixOf_append_singleton {p x : List Bool} {b : Bool}
    (hp : p.length < x.length) :
    (p ++ [b]).isPrefixOf x = true ↔ p.isPrefixOf x = true ∧ x.getD p.length false = b := by
  simp only [isPrefixOf_eq_take_beq, List.length_append, List.length_singleton, beq_iff_eq,
    List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some,
    List.getD_eq_getElem _ _ hp]
  exact ⟨fun h => (List.append_inj h (List.length_take_of_le hp.le)).imp_right
    (fun h2 => List.singleton_injective h2), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- Whether the candidate circuit `w` agrees at point `x` in the subcube `p` (tested by
`p.isPrefixOf x`) with the child certificate `w₀` (if `x[p.length] = false`) or `w₁`
(if `x[p.length] = true`). -/
def agreesOnPoint (n s : ℕ) (p w₀ w₁ w x : List Bool) : Bool :=
  !p.isPrefixOf x ||
    (evalCertificate n s w x ==
      if x.getD p.length false then evalCertificate n s w₁ x else evalCertificate n s w₀ x)

open ComputableInPolyTime in
/-- `agreesOnPoint` is computable in polynomial time when `n` and `s` are given in unary. -/
theorem computableInPolyTime_agreesOnPoint {γ : Type} {encIn : γ ↪ List Bool}
    {n s : γ → ℕ} {p w₀ w₁ w x : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hp : ComputableInPolyTime p encIn encBits)
    (hw₀ : ComputableInPolyTime w₀ encIn encBits)
    (hw₁ : ComputableInPolyTime w₁ encIn encBits)
    (hw : ComputableInPolyTime w encIn encBits)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime
      (fun a => agreesOnPoint (n a) (s a) (p a) (w₀ a) (w₁ a) (w a) (x a)) encIn encBool := by
  have hin : ComputableInPolyTime (fun a => (p a).isPrefixOf (x a)) encIn encBool := by
    simp only [isPrefixOf_eq_take_beq]
    polytime
  polytime [agreesOnPoint]

/-- Whether the candidate circuit `w` agrees on the subcube `p` with the child certificates `w₀`
(on `p ++ [false]`) and `w₁` (on `p ++ [true]`) at every `n`-bit input. -/
def AgreesWithChildren (n s : ℕ) (p w₀ w₁ w : List Bool) : Prop :=
  ∀ x : List Bool, x.length = n → agreesOnPoint n s p w₀ w₁ w x = true

/-- `w` is a canonical certificate of length `certLength n s` encoding a valid size-`s` circuit on
`n` inputs that agrees with `w₀` on `p ++ [false]` and with `w₁` on `p ++ [true]`. -/
def IsMergedCert (n s : ℕ) (p w₀ w₁ w : List Bool) : Prop :=
  w.length = certLength n s ∧ validCertificate n s w = true ∧ AgreesWithChildren n s p w₀ w₁ w

/-- `w` is the lexicographically smallest (`BitString.wordLt`) certificate satisfying
`IsMergedCert n s p w₀ w₁`. -/
def IsMinMergedCert (n s : ℕ) (p w₀ w₁ w : List Bool) : Prop :=
  IsMergedCert n s p w₀ w₁ w ∧
    ∀ w' : List Bool, w'.length = certLength n s →
      IsMergedCert n s p w₀ w₁ w' → BitString.wordLt w' w = false

/-! ### `CircuitMinMergeLanguage` and nonuniform quantifier elimination -/

/-- The width `certLength n s + 1` of a child state vector `(ok, w)`, consisting of one validity
bit followed by a certificate of length `certLength n s`. -/
def stateWidth (n s : ℕ) : ℕ := certLength n s + 1

/-- The fixed parameters `(arity, size, subcube, bitIndex)` of a query to
`CircuitMinMergeLanguage`: arity and size bound in unary, subcube prefix, and output bit index in
unary. -/
@[ext] structure MergeHeader : Type where
  /-- Truth-table arity `n`. -/
  arity : ℕ
  /-- Circuit size bound `s`. -/
  size : ℕ
  /-- Subcube prefix `p`. -/
  subcube : List Bool
  /-- Output bit index `j`. -/
  bitIndex : ℕ
  deriving DecidableEq

/-- Encoding of `MergeHeader` with `arity`, `size`, `bitIndex` in unary and `subcube` as raw
bits. -/
enc_structure encHeader : MergeHeader where
  arity : encUnary,
  size : encUnary,
  subcube : encBits,
  bitIndex : encUnary

attribute [fun_prop] encHeader_arity_polyTime encHeader_size_polyTime encHeader_subcube_polyTime
  encHeader_bitIndex_polyTime encHeader_mk_polyTime

/-- An input `⟨hdr, childStates⟩` to `CircuitMinMergeLanguage`, where `childStates` concatenates
the two child state vectors `(ok₀, w₀)` and `(ok₁, w₁)` of width `stateWidth n s`. -/
@[ext] structure MergeInput : Type where
  /-- Query header `(arity, size, subcube, bitIndex)`. -/
  header : MergeHeader
  /-- Concatenated child state vectors `(ok₀, w₀) ++ (ok₁, w₁)`. -/
  childStates : List Bool
  deriving DecidableEq

/-- Encoding of `MergeInput` pairing `encHeader` with `encBits`, so
`encMerge ⟨hdr, v⟩ = delimit (encHeader hdr) ++ v`. -/
enc_structure encMerge : MergeInput where
  header : encHeader,
  childStates : encBits

attribute [fun_prop] encMerge_header_polyTime encMerge_childStates_polyTime encMerge_mk_polyTime

/-- Extract the left child validity bit `ok₀` from a `MergeInput`. -/
def mergeOk₀ (a : MergeInput) : Bool := a.childStates.getD 0 false

/-- Extract the left child certificate `w₀` of length `certLength n s` from a `MergeInput`. -/
def mergeCert₀ (a : MergeInput) : List Bool :=
  (a.childStates.drop 1).take (certLength a.header.arity a.header.size)

/-- Extract the right child validity bit `ok₁` from a `MergeInput`. -/
def mergeOk₁ (a : MergeInput) : Bool :=
  a.childStates.getD (stateWidth a.header.arity a.header.size) false

/-- Extract the right child certificate `w₁` of length `certLength n s` from a `MergeInput`. -/
def mergeCert₁ (a : MergeInput) : List Bool :=
  (a.childStates.drop (stateWidth a.header.arity a.header.size + 1)).take
    (certLength a.header.arity a.header.size)

/-- **The `CircuitMinMergeLanguage` decision problem**, adapted from `Circuit-Min-Merge` in
[McKayMurrayWilliams2019, Section 2.1]: given header parameters `⟨n, s, p, j⟩` and concatenated
child states `v` representing `(ok₀, w₀)` and `(ok₁, w₁)` for the two half-subcubes `p ++ [false]`
and `p ++ [true]` (rather than `t` intervals), accepts when `ok₀ = true`, `ok₁ = true`, and there
is a `BitString.wordLt`-least valid size-`≤ s` merged certificate `w` (`IsMinMergedCert n s p w₀ w₁
w`, rather than a minimum-size circuit) whose `j`-th output bit (`true` at `j = 0`, and bit `j - 1`
of `w` at `j > 0`) is `true`. -/
def CircuitMinMergeLanguage : Set MergeInput :=
  {a | mergeOk₀ a = true ∧ mergeOk₁ a = true ∧
    ∃ w : List Bool,
      IsMinMergedCert a.header.arity a.header.size a.header.subcube (mergeCert₀ a) (mergeCert₁ a)
        w ∧
      (a.header.bitIndex == 0 || w.getD (a.header.bitIndex - 1) false) = true}

/-! #### Polynomial-time projections of a `MergeInput`

The arity `n` and size bound `s` are read from the header in unary; the derived widths
`certLength n s` and `stateWidth n s` are then unary arithmetic. -/

/-- The certificate length `certLength n s` of a merge query is polynomial-time in unary. -/
@[local fun_prop]
private theorem computableInPolyTime_mergeCertLength :
    ComputableInPolyTime (fun a : MergeInput => certLength a.header.arity a.header.size)
      encMerge encUnary := by
  polytime [certLength]

/-- The child state width `stateWidth n s` of a merge query is polynomial-time in unary. -/
@[local fun_prop]
private theorem computableInPolyTime_mergeStateWidth :
    ComputableInPolyTime (fun a : MergeInput => stateWidth a.header.arity a.header.size)
      encMerge encUnary := by
  polytime [stateWidth]

@[local fun_prop]
private theorem computableInPolyTime_mergeCert₀ :
    ComputableInPolyTime mergeCert₀ encMerge encBits := by
  polytime [mergeCert₀]

@[local fun_prop]
private theorem computableInPolyTime_mergeCert₁ :
    ComputableInPolyTime mergeCert₁ encMerge encBits := by
  polytime [mergeCert₁]

private theorem isMergedCert_mem_PPolyOn (hNP : NP encBits ⊆ PPolyOn encBits) :
    {q : MergeInput × List Bool |
      IsMergedCert q.1.header.arity q.1.header.size q.1.header.subcube
        (mergeCert₀ q.1) (mergeCert₁ q.1) q.2} ∈
      PPolyOn (encProd encMerge encBits) := by
  let encQ := encProd encMerge encBits
  have hlen : {q : MergeInput × List Bool |
      q.2.length = certLength q.1.header.arity q.1.header.size} ∈ PPolyOn encQ := by
    simpa [decide_eq_true_eq] using PPolyOn.of_computableInPolyTime (by polytime [certLength] :
      ComputableInPolyTime (fun q : MergeInput × List Bool =>
        decide (q.2.length = certLength q.1.header.arity q.1.header.size)) encQ encBool)
  have hvalid : {q : MergeInput × List Bool |
      validCertificate q.1.header.arity q.1.header.size q.2 = true} ∈ PPolyOn encQ :=
    PPolyOn.of_computableInPolyTime
      (computableInPolyTime_validCertificate (by polytime) (by polytime) (by polytime))
  have hagrees : {q : MergeInput × List Bool |
      AgreesWithChildren q.1.header.arity q.1.header.size q.1.header.subcube
        (mergeCert₀ q.1) (mergeCert₁ q.1) q.2} ∈ PPolyOn encQ :=
    PPolyOn.forall_of_computableInPolyTime_length hNP (by polytime)
      (PPolyOn.of_computableInPolyTime (computableInPolyTime_agreesOnPoint (by polytime)
        (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)))
  exact PPolyOn.inf hlen (PPolyOn.inf hvalid hagrees)

private theorem isMinMergedCert_mem_PPolyOn (hNP : NP encBits ⊆ PPolyOn encBits) :
    {q : MergeInput × List Bool |
      IsMinMergedCert q.1.header.arity q.1.header.size q.1.header.subcube
        (mergeCert₀ q.1) (mergeCert₁ q.1) q.2} ∈
      PPolyOn (encProd encMerge encBits) := by
  have hmerged := isMergedCert_mem_PPolyOn hNP
  refine PPolyOn.inf hmerged
    (PPolyOn.forall_of_computableInPolyTime_length hNP (by polytime [certLength])
      (PPolyOn.imp ?_ ?_))
  · exact PolyTimeReducible.mem_PPolyOn ⟨fun r => (r.1.1, r.2), by polytime, fun _ => Iff.rfl⟩
      hmerged
  · simpa [Bool.not_eq_true'] using PPolyOn.of_computableInPolyTime (by polytime :
      ComputableInPolyTime (fun r : (MergeInput × List Bool) × List Bool =>
        !(BitString.wordLt r.2 r.1.2)) (encProd (encProd encMerge encBits) encBits) encBool)

/-- **Under `NP ⊆ P/poly`, `CircuitMinMergeLanguage` has polynomial-size circuits.** Since
`CircuitMinMergeLanguage` is defined by bounded existential and universal quantifiers over
polynomial-time predicates, nonuniform quantifier elimination puts it in `PPolyOn encMerge`
[McKayMurrayWilliams2019, Section 2.1 and Section 5 (proof of Theorem 1.4)]. -/
theorem circuitMinMergeLanguage_mem_PPolyOn (hNP : NP encBits ⊆ PPolyOn encBits) :
    CircuitMinMergeLanguage ∈ PPolyOn encMerge := by
  have hok : {a : MergeInput | mergeOk₀ a = true ∧ mergeOk₁ a = true} ∈ PPolyOn encMerge := by
    simpa [Bool.and_eq_true] using PPolyOn.of_computableInPolyTime
      (by polytime [mergeOk₀, mergeOk₁] :
        ComputableInPolyTime (fun a : MergeInput => mergeOk₀ a && mergeOk₁ a) encMerge encBool)
  have hex : {a : MergeInput |
      ∃ w : List Bool, w.length = certLength a.header.arity a.header.size ∧
        (IsMinMergedCert a.header.arity a.header.size a.header.subcube
            (mergeCert₀ a) (mergeCert₁ a) w ∧
          (a.header.bitIndex == 0 || w.getD (a.header.bitIndex - 1) false) = true)} ∈
      PPolyOn encMerge :=
    PPolyOn.exists_of_computableInPolyTime_length hNP computableInPolyTime_mergeCertLength
      (PPolyOn.inf (isMinMergedCert_mem_PPolyOn hNP)
        (PPolyOn.of_computableInPolyTime (by polytime)))
  convert PPolyOn.inf hok hex using 1
  ext a
  simp only [CircuitMinMergeLanguage, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => exists_congr fun w =>
    ⟨fun ⟨hmin, hbit⟩ => ⟨hmin.1.1, hmin, hbit⟩, fun ⟨_, hmin, hbit⟩ => ⟨hmin, hbit⟩⟩

/-! ### Subcube certificates and semantic tree synthesis -/

/-- `w` is a canonical certificate of length `certLength n s` encoding a valid size-`s` circuit on
`n` inputs that computes `f` on every point in the subcube `p` (tested via `p.isPrefixOf`). -/
def IsSubcubeCert (n s : ℕ) (f : BooleanFunction n) (p w : List Bool) : Prop :=
  w.length = certLength n s ∧ validCertificate n s w = true ∧
    ∀ x : BitString n, p.isPrefixOf (List.ofFn x) = true → evalCertificate n s w (List.ofFn x) = f x

/-- `w` is the lexicographically smallest (`BitString.wordLt`) certificate satisfying
`IsSubcubeCert n s f p`. -/
def IsMinSubcubeCert (n s : ℕ) (f : BooleanFunction n) (p w : List Bool) : Prop :=
  IsSubcubeCert n s f p w ∧
    ∀ w' : List Bool, w'.length = certLength n s →
      IsSubcubeCert n s f p w' → BitString.wordLt w' w = false

private theorem exists_isMinSubcubeCert_iff {n s : ℕ} {f : BooleanFunction n} {p : List Bool} :
    (∃ w, IsMinSubcubeCert n s f p w) ↔ ∃ w, IsSubcubeCert n s f p w :=
  ⟨fun ⟨w, hw, _⟩ => ⟨w, hw⟩,
    fun ⟨w₀, hw₀⟩ => (exists_wordLt_min ⟨w₀, hw₀.1, hw₀⟩).imp fun _ h => h.2⟩

private theorem isMinMergedCert_iff_isMinSubcubeCert {n s : ℕ} {f : BooleanFunction n}
    {p w₀ w₁ w : List Bool} (hp : p.length < n)
    (hw₀ : IsSubcubeCert n s f (p ++ [false]) w₀)
    (hw₁ : IsSubcubeCert n s f (p ++ [true]) w₁) :
    IsMinMergedCert n s p w₀ w₁ w ↔ IsMinSubcubeCert n s f p w := by
  have hiff (w' : List Bool) : IsMergedCert n s p w₀ w₁ w' ↔ IsSubcubeCert n s f p w' := by
    have hrhs (x : BitString n) (hx : p.isPrefixOf (List.ofFn x) = true) :
        (if (List.ofFn x).getD p.length false then evalCertificate n s w₁ (List.ofFn x)
          else evalCertificate n s w₀ (List.ofFn x)) = f x := by
      cases hb : (List.ofFn x).getD p.length false
      · exact hw₀.2.2 x ((isPrefixOf_append_singleton (by simpa using hp)).2 ⟨hx, hb⟩)
      · exact hw₁.2.2 x ((isPrefixOf_append_singleton (by simpa using hp)).2 ⟨hx, hb⟩)
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · have hpt := h (List.ofFn x) List.length_ofFn
      simp only [agreesOnPoint, hx, Bool.not_true, Bool.false_or, beq_iff_eq] at hpt
      exact hpt.trans (hrhs x hx)
    · obtain ⟨y, rfl⟩ : ∃ y : BitString n, List.ofFn y = x :=
        ⟨BitString.ofList n x, BitString.ofFn_ofList hx⟩
      cases hin : p.isPrefixOf (List.ofFn y)
      · simp [agreesOnPoint, hin]
      · simp only [agreesOnPoint, hin, Bool.not_true, Bool.false_or, beq_iff_eq, h y hin,
          hrhs y hin]
  exact and_congr (hiff w) (forall_congr' fun w' => imp_congr_right fun _ =>
    imp_congr_left (hiff w'))

open Classical in
/-- The `stateWidth n s`-bit state vector of subcube `p` for `f`: bit `0` records whether a size-`s`
circuit certificate exists for `f` on `p`, and bits `1 .. certLength n s` record the
lexicographically smallest such certificate (or all `false` if none exists). -/
noncomputable def subcubeState (n s : ℕ) (f : BooleanFunction n) (p : List Bool) :
    BitString (stateWidth n s) :=
  fun j => decide (∃ w : List Bool, IsMinSubcubeCert n s f p w ∧
    ((j : ℕ) == 0 || w.getD ((j : ℕ) - 1) false) = true)

private theorem subcubeState_eq_true_iff (n s : ℕ) (f : BooleanFunction n) (p : List Bool)
    (j : Fin (stateWidth n s)) :
    subcubeState n s f p j = true ↔
      ∃ w : List Bool, IsMinSubcubeCert n s f p w ∧
        ((j : ℕ) == 0 || w.getD ((j : ℕ) - 1) false) = true :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

private theorem drop_one_ofFn_subcubeState_eq {n s : ℕ} {f : BooleanFunction n}
    {p w : List Bool} (hw : IsMinSubcubeCert n s f p w) :
    (List.ofFn (subcubeState n s f p)).drop 1 = w := by
  refine List.ext_getElem (by rw [List.length_drop, List.length_ofFn, stateWidth, hw.1.1,
    Nat.add_sub_cancel]) fun i h1 h2 => ?_
  rw [List.getElem_drop, List.getElem_ofFn, Bool.eq_iff_iff, subcubeState_eq_true_iff]
  simp only [Nat.add_sub_cancel_left, beq_eq_false_iff_ne.2 (show 1 + i ≠ 0 by omega),
    Bool.false_or]
  refine ⟨fun ⟨w', hw', hbit⟩ => ?_, fun hbit => ⟨w, hw, by rwa [List.getD_eq_getElem _ _ h2]⟩⟩
  have h12 := hw.2 w' hw'.1.1 hw'.1
  have h21 := hw'.2 w hw.1.1 hw.1
  rw [← BitString.ofFn_ofList hw'.1.1, ← BitString.ofFn_ofList hw.1.1,
    Bool.eq_false_iff, ne_eq, BitString.wordLt_ofFn_iff] at h12 h21
  obtain rfl : w' = w := by
    rw [← BitString.ofFn_ofList hw'.1.1, ← BitString.ofFn_ofList hw.1.1]
    exact congrArg (List.ofFn ∘ ofLex) (le_antisymm (not_lt.1 h21) (not_lt.1 h12))
  rwa [List.getD_eq_getElem _ _ h2] at hbit

private theorem mergeFields_append_ofFn {n s : ℕ} (p : List Bool) (j : ℕ)
    (v₀ v₁ : BitString (stateWidth n s)) :
    let a : MergeInput := ⟨⟨n, s, p, j⟩, List.ofFn (Fin.append v₀ v₁)⟩
    mergeOk₀ a = v₀ ⟨0, Nat.succ_pos _⟩ ∧
    mergeOk₁ a = v₁ ⟨0, Nat.succ_pos _⟩ ∧
    mergeCert₀ a = (List.ofFn v₀).drop 1 ∧
    mergeCert₁ a = (List.ofFn v₁).drop 1 := by
  have hpos : 0 < stateWidth n s := Nat.succ_pos _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mergeOk₀, List.ofFn_fin_append]
    rw [List.getD_append _ _ _ _ (List.length_ofFn.symm ▸ hpos), List.getD_ofFn_of_lt v₀ hpos]
  · simp only [mergeOk₁, List.ofFn_fin_append]
    rw [List.getD_append_right _ _ _ _ List.length_ofFn.le, List.length_ofFn, Nat.sub_self,
      List.getD_ofFn_of_lt v₁ hpos]
  · simp only [mergeCert₀, List.ofFn_fin_append]
    rw [List.drop_append_of_le_length (List.length_ofFn.symm ▸ Nat.succ_le_succ (Nat.zero_le _)),
      List.take_left' (by rw [List.length_drop, List.length_ofFn, stateWidth, Nat.add_sub_cancel])]
  · simp only [mergeCert₁, List.ofFn_fin_append, List.drop_append]
    rw [List.length_ofFn, List.drop_eq_nil_of_le (List.length_ofFn.symm ▸ Nat.le_succ _),
      List.nil_append, Nat.add_sub_cancel_left,
      List.take_of_length_le (by rw [List.length_drop, List.length_ofFn, stateWidth,
        Nat.add_sub_cancel])]

/-- The multi-output merge step obtained by hardwiring the header `⟨n, s, p, j⟩` into the
slices of a language `L` for each output bit `j : Fin (stateWidth n s)`. When `L` encodes
`CircuitMinMergeLanguage`, it maps the states of the half-subcubes `p ++ [false]` and
`p ++ [true]` to the state of `p` (`Cslib.MCSP.mergeVec_eq_subcubeState`). -/
@[no_expose] noncomputable def mergeVec (L : Language Bool) (n s : ℕ) (p : List Bool)
    (y : BitString (stateWidth n s + stateWidth n s)) : BitString (stateWidth n s) :=
  fun j =>
    let f := delimit (encHeader ⟨n, s, p, (j : ℕ)⟩)
    L.slice (f.length + (stateWidth n s + stateWidth n s))
      (substitute (prependInputs (BitString.ofList f.length f)) y)

/-- **One merge step.** If `L` encodes `CircuitMinMergeLanguage` under `encMerge`, then
`mergeVec L n s p` maps the states of the half-subcubes `p ++ [false]` and `p ++ [true]` to the
state of `p`, for every proper prefix `p` of an `n`-bit input. -/
theorem mergeVec_eq_subcubeState {L : Language Bool}
    (hL : ∀ a : MergeInput, a ∈ CircuitMinMergeLanguage ↔ encMerge a ∈ L)
    {n s : ℕ} (f : BooleanFunction n) {p : List Bool} (hp : p.length < n) :
    mergeVec L n s p
      (Fin.append (subcubeState n s f (p ++ [false])) (subcubeState n s f (p ++ [true]))) =
      subcubeState n s f p := by
  funext j
  set y := Fin.append (subcubeState n s f (p ++ [false])) (subcubeState n s f (p ++ [true]))
  set hdr : MergeHeader := ⟨n, s, p, (j : ℕ)⟩
  set fh := delimit (encHeader hdr)
  have hofFn : List.ofFn (substitute (prependInputs (BitString.ofList fh.length fh)) y) =
      encMerge ⟨hdr, List.ofFn y⟩ := by
    rw [substitute_prependInputs, List.ofFn_fin_append, BitString.ofFn_ofList rfl, encMerge_apply]
    rfl
  rw [Bool.eq_iff_iff]
  change L.slice (fh.length + (stateWidth n s + stateWidth n s))
      (substitute (prependInputs (BitString.ofList fh.length fh)) y) = true ↔
    subcubeState n s f p j = true
  have ⟨hok0, hok1, hcert0, hcert1⟩ :=
    mergeFields_append_ofFn p (j : ℕ) (subcubeState n s f (p ++ [false]))
      (subcubeState n s f (p ++ [true]))
  rw [Language.slice_eq_true_iff, hofFn, ← hL ⟨hdr, List.ofFn y⟩, subcubeState_eq_true_iff]
  simp only [CircuitMinMergeLanguage, Set.mem_ofPred_eq, hdr, y, hok0, hok1, hcert0, hcert1,
    subcubeState_eq_true_iff, beq_self_eq_true, Bool.true_or, and_true,
    exists_isMinSubcubeCert_iff]
  by_cases h01 : (∃ w₀, IsSubcubeCert n s f (p ++ [false]) w₀) ∧
      ∃ w₁, IsSubcubeCert n s f (p ++ [true]) w₁
  · obtain ⟨w₀, hw₀⟩ := exists_isMinSubcubeCert_iff.2 h01.1
    obtain ⟨w₁, hw₁⟩ := exists_isMinSubcubeCert_iff.2 h01.2
    simp [h01, drop_one_ofFn_subcubeState_eq hw₀, drop_one_ofFn_subcubeState_eq hw₁,
      isMinMergedCert_iff_isMinSubcubeCert hp hw₀.1 hw₁.1]
  · exact ⟨fun ⟨h0, h1, _⟩ => absurd ⟨h0, h1⟩ h01, fun ⟨w, hmin, _⟩ =>
      have hsub (b : Bool) : IsSubcubeCert n s f (p ++ [b]) w :=
        ⟨hmin.1.1, hmin.1.2.1, fun x hx =>
          hmin.1.2.2 x ((isPrefixOf_append_singleton (by simpa using hp)).1 hx).1⟩
      absurd ⟨⟨w, hsub false⟩, ⟨w, hsub true⟩⟩ h01⟩

private theorem complexity_mergeVec_le (L : Language Bool) (n s : ℕ) (p : List Bool) {M : ℕ}
    (hM : ∀ j : Fin (stateWidth n s),
      complexity interpretation
        (single (L.slice ((delimit (encHeader ⟨n, s, p, (j : ℕ)⟩)).length +
          (stateWidth n s + stateWidth n s)))) ≤ M) :
    complexity interpretation (mergeVec L n s p) ≤ stateWidth n s * (M + 2) :=
  (complexity_pi_le _).trans <| by
    simpa only [mergeVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        (complexity_substitute_le _ _).trans (Nat.add_le_add_right (hM j) 2)

private theorem complexity_single_comp_proj_le {m : ℕ} (g : Bool → Bool) (i₀ : Fin m) :
    complexity interpretation (single fun x : BitString m => g (x i₀)) ≤ 1 := by
  cases h0 : g false <;> cases h1 : g true
  · exact (Synthesis.of_forall_eq_const (s := inputs m) false fun x => by
      cases x i₀ <;> assumption).complexity_le
  · simp [show g = id from funext fun b => by cases b <;> assumption, complexity_single_proj]
  · simpa [show g = not from funext fun b => by cases b <;> simp [h0, h1], complexity_single_proj]
      using complexity_not_le (fun x : BitString m => x i₀)
  · exact (Synthesis.of_forall_eq_const (s := inputs m) true fun x => by
      cases x i₀ <;> assumption).complexity_le

/-- The state of a full-length prefix `p`, a single point of `{0, 1} ^ n`, depends only on the
value of `f` at that point. -/
theorem subcubeState_congr_of_length_eq {n s : ℕ} {f₁ f₂ : BooleanFunction n}
    {p : List Bool} (hp : p.length = n)
    (hf : f₁ (BitString.ofList n p) = f₂ (BitString.ofList n p)) :
    subcubeState n s f₁ p = subcubeState n s f₂ p := by
  have hsub (w : List Bool) : IsSubcubeCert n s f₁ p w ↔ IsSubcubeCert n s f₂ p w := by
    refine and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun hx => ?_
    have hx' : List.ofFn x = p := by
      simpa [isPrefixOf_eq_take_beq, hp, List.take_of_length_le List.length_ofFn.le] using hx
    rw [← BitString.ofList_ofFn (bits := x), hx', hf]
  funext j
  rw [Bool.eq_iff_iff, subcubeState_eq_true_iff, subcubeState_eq_true_iff]
  exact exists_congr fun w => and_congr_left fun _ =>
    and_congr (hsub w) (forall_congr' fun w' => imp_congr_right fun _ => imp_congr_left (hsub w'))

private theorem complexity_subcubeState_tree_le {L : Language Bool}
    (hL : ∀ a : MergeInput, a ∈ CircuitMinMergeLanguage ↔ encMerge a ∈ L)
    {n s M : ℕ}
    (hM : ∀ p : List Bool, p.length ≤ n → ∀ j : Fin (stateWidth n s),
      complexity interpretation
        (single (L.slice ((delimit (encHeader ⟨n, s, p, (j : ℕ)⟩)).length +
          (stateWidth n s + stateWidth n s)))) ≤ M) :
    ∀ (k : ℕ) (p : List Bool), p.length + k = n →
      complexity interpretation
        (fun T : BitString (2 ^ n) => subcubeState n s ((truthTable n).symm T) p) ≤
        2 ^ k * stateWidth n s + (2 ^ k - 1) * (stateWidth n s * (M + 2))
  | 0, p, hp => by
    let i₀ : Fin (2 ^ n) := BitString.equivFin n (BitString.ofList n p)
    rw [show (fun T : BitString (2 ^ n) => subcubeState n s ((truthTable n).symm T) p) =
        fun T j => subcubeState n s (fun _ => T i₀) p j from funext fun T =>
      subcubeState_congr_of_length_eq (f₁ := (truthTable n).symm T) (f₂ := fun _ => T i₀)
        (by omega) rfl]
    refine (complexity_pi_le _).trans ?_
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      complexity_single_comp_proj_le (fun b => subcubeState n s (fun _ => b) p j) i₀
  | k + 1, p, hp => by
    have hlt : p.length < n := by omega
    have ih0 := complexity_subcubeState_tree_le hL hM k (p ++ [false])
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hp)
    have ih1 := complexity_subcubeState_tree_le hL hM k (p ++ [true])
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hp)
    rw [show (fun T : BitString (2 ^ n) => subcubeState n s ((truthTable n).symm T) p) =
        mergeVec L n s p ∘ fun T =>
          Fin.append (subcubeState n s ((truthTable n).symm T) (p ++ [false]))
            (subcubeState n s ((truthTable n).symm T) (p ++ [true])) from
      funext fun T => (mergeVec_eq_subcubeState hL ((truthTable n).symm T) hlt).symm]
    calc _ ≤ _ + complexity interpretation (mergeVec L n s p) :=
          complexity_comp_le (I := interpretation) _ _
      _ ≤ _ + stateWidth n s * (M + 2) :=
          Nat.add_le_add ((complexity_append_le _ _).trans (Nat.add_le_add ih0 ih1))
            (complexity_mergeVec_le L n s p (hM p hlt.le))
      _ = _ := by
          zify [Nat.one_le_two_pow]
          ring

/-- Bit `0` of the state of the root subcube (the empty prefix) of the function with truth
table `T` is the answer of `MCSP[s]` (`GapMCSP.yesSet s`) on `T`. -/
theorem subcubeState_nil_zero_eq_slice_yesSet (s : ℕ → ℕ) (n : ℕ) (T : BitString (2 ^ n)) :
    subcubeState n (s n) ((truthTable n).symm T) [] ⟨0, Nat.succ_pos _⟩ =
      (GapMCSP.yesSet s).slice (2 ^ n) T := by
  rw [Bool.eq_iff_iff, GapMCSP.slice_yesSet_eq_true_iff, subcubeState_eq_true_iff]
  simp only [beq_self_eq_true, Bool.true_or, and_true, exists_isMinSubcubeCert_iff]
  constructor
  · rintro ⟨w, _, hvalid, heval⟩
    obtain ⟨C, hcS, hC⟩ := exists_circuit_of_validCertificate hvalid
    exact complexity_le_iff.2 ⟨C, Circuit.computes_single_iff.2 fun x =>
      (hC x).trans (heval x (by simp)), hcS⟩
  · intro h
    obtain ⟨C, hC, hcS⟩ := complexity_le_iff.1 h
    obtain ⟨w, hlen, hvalid, heval⟩ := exists_validCertificate_of_circuit C hcS
    exact ⟨w, hlen, hvalid, fun x _ => (heval x).trans (Circuit.computes_single_iff.1 hC x)⟩

/-! ### Main theorems: MMW19 circuit upper bound and hardness magnification -/

/-- **McKay–Murray–Williams circuit upper bound for `MCSP[s]` under `NP ⊆ P/poly`**
[McKayMurrayWilliams2019, Lemma 3.1 and Section 5 (proof of Theorem 1.4, `C = P/poly` case)]: if
`NP ⊆ P/poly`, then there is a constant `c > 0` such that for every size schedule `s : ℕ → ℕ` and
every `n`, the `2 ^ n`-bit slice of `GapMCSP.yesSet s` has circuit complexity at most
`2 ^ n * c * (n + s n + 1) ^ c`. The proof composes the `P/poly` circuit for
`CircuitMinMergeLanguage` across a binary merge tree over the `2 ^ n` subcubes of `{0, 1} ^ n`
(rather than a `d`-ary tree with `ℓ = s³`). -/
theorem exists_complexity_yesSet_le_of_NP_subset_PPoly
    (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ c > 0, ∀ (s : ℕ → ℕ) (n : ℕ),
      complexity interpretation (single ((GapMCSP.yesSet s).slice (2 ^ n))) ≤
        2 ^ n * c * (n + s n + 1) ^ c := by
  obtain ⟨L, hL_PPoly, hL⟩ := circuitMinMergeLanguage_mem_PPolyOn hNP
  obtain ⟨c₀, hc₀⟩ := mem_PPoly_iff_exists_mem_SIZE.1 hL_PPoly
  let c : ℕ := max (6 * (c₀ * 49 ^ c₀ + 3) + 1) (2 * c₀ + 2)
  refine ⟨c, by omega, fun s n => ?_⟩
  let N : ℕ := n + s n + 1
  let M : ℕ := c₀ * (48 * N ^ 2 + 1) ^ c₀
  have hM (p : List Bool) (hp : p.length ≤ n) (j : Fin (stateWidth n (s n))) :
      complexity interpretation
        (single (L.slice ((delimit (encHeader ⟨n, s n, p, (j : ℕ)⟩)).length +
          (stateWidth n (s n) + stateWidth n (s n))))) ≤ M := by
    refine (hc₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ 1) _))
    have hj := j.isLt
    have hsw := certLength_le_three_mul_sq n (s n)
    simp only [encHeader_apply, encHeaderFields, length_delimit, length_encProd, encUnary_apply,
      List.length_replicate, encBits_apply, stateWidth, N] at hj ⊢
    nlinarith only [hp, hj, hsw]
  have h1N : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N (Nat.succ_pos _)
  have hsw : stateWidth n (s n) ≤ 6 * N ^ 2 := by
    have := certLength_le_three_mul_sq n (s n)
    dsimp only [stateWidth, N] at h1N ⊢
    omega
  have hM_le : M + 3 ≤ (c₀ * 49 ^ c₀ + 3) * (N ^ 2) ^ c₀ := by
    have h1 : M ≤ c₀ * 49 ^ c₀ * (N ^ 2) ^ c₀ := by
      simpa only [M, Nat.mul_pow, Nat.mul_assoc] using
        Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left (show 48 * N ^ 2 + 1 ≤ 49 * N ^ 2 by omega) c₀)
    nlinarith only [h1, Nat.one_le_pow c₀ (N ^ 2) h1N]
  calc _ ≤ 2 ^ n * (stateWidth n (s n) * (M + 3)) := by
        rw [show single ((GapMCSP.yesSet s).slice (2 ^ n)) =
            (single fun v : BitString (stateWidth n (s n)) => v ⟨0, Nat.succ_pos _⟩) ∘
              fun T => subcubeState n (s n) ((truthTable n).symm T) [] from
          funext fun T => funext fun i =>
            Subsingleton.elim i 0 ▸ (subcubeState_nil_zero_eq_slice_yesSet s n T).symm]
        refine (complexity_comp_le (I := interpretation) _ _).trans ?_
        rw [complexity_single_proj, add_zero]
        refine (complexity_subcubeState_tree_le hL hM n [] (by simp)).trans ?_
        nlinarith only [Nat.mul_le_mul_right (stateWidth n (s n) * (M + 2)) (Nat.sub_le (2 ^ n) 1)]
    _ ≤ 2 ^ n * ((6 * N ^ 2) * ((c₀ * 49 ^ c₀ + 3) * (N ^ 2) ^ c₀)) := by gcongr
    _ = 2 ^ n * (6 * (c₀ * 49 ^ c₀ + 3) * N ^ (2 * c₀ + 2)) := by
        rw [← Nat.pow_mul, mul_comm 2 c₀]
        ring
    _ ≤ 2 ^ n * (c * N ^ c) := by gcongr <;> omega
    _ = 2 ^ n * c * (n + s n + 1) ^ c := by rw [Nat.mul_assoc]

/-- **McKay–Murray–Williams circuit upper bound for `MCSP[n ^ k]` under `NP ⊆ P/poly`**
[McKayMurrayWilliams2019, Lemma 3.1 and Section 5 (proof of Theorem 1.4, `C = P/poly` case)]: if
`NP ⊆ P/poly`, then for every degree `k`, there is `c > 0` such that the `2 ^ n`-bit slice of
`GapMCSP.yesSet (fun m => m ^ k)` has circuit complexity at most `2 ^ n * c * (n + 1) ^ c`. -/
theorem exists_complexity_yesSet_pow_le_of_NP_subset_PPoly
    (hNP : NP encBits ⊆ PPolyOn encBits) (k : ℕ) :
    ∃ c > 0, ∀ n : ℕ,
      complexity interpretation (single ((GapMCSP.yesSet fun m => m ^ k).slice (2 ^ n))) ≤
        2 ^ n * c * (n + 1) ^ c := by
  obtain ⟨c₀, _, hc₀⟩ := exists_complexity_yesSet_le_of_NP_subset_PPoly hNP
  let c : ℕ := max (c₀ * 2 ^ c₀) (max ((k + 1) * c₀) 1)
  refine ⟨c, by positivity, fun n => ?_⟩
  have hbase : n + n ^ k + 1 ≤ 2 * (n + 1) ^ (k + 1) := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero k) (n + 1)
    have : n ^ k ≤ (n + 1) ^ (k + 1) :=
      (Nat.pow_le_pow_left (Nat.le_add_right n 1) k).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_right k 1))
    omega
  calc _ ≤ 2 ^ n * c₀ * (n + n ^ k + 1) ^ c₀ := hc₀ (fun m => m ^ k) n
    _ ≤ 2 ^ n * c₀ * (2 * (n + 1) ^ (k + 1)) ^ c₀ := by gcongr
    _ = 2 ^ n * (c₀ * 2 ^ c₀ * (n + 1) ^ ((k + 1) * c₀)) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
        ring
    _ ≤ 2 ^ n * (c * (n + 1) ^ c) := by gcongr <;> omega
    _ = 2 ^ n * c * (n + 1) ^ c := by rw [Nat.mul_assoc]

/-- **Hardness magnification for `MCSP[s]` against `NP ⊆ P/poly`**
[McKayMurrayWilliams2019, Theorem 1.4, third bullet]: if for every `c > 0` there exist a schedule
`s` and input arity `n` such that the `2 ^ n`-bit slice of `GapMCSP.yesSet s` requires more than
`2 ^ n * c * (n + s n + 1) ^ c` gates, then `NP ⊄ P/poly`.

Relative to the paper's statement, this specializes `search-MCSP^A[s]` to decision
`GapMCSP.yesSet s` (`MCSP[s]`), sets `A = ∅`, uses fan-in-2 De Morgan circuits counting all gates,
and assumes a size-only lower bound rather than a combined size-and-depth lower bound. -/
theorem not_NP_subset_PPoly_of_yesSet_hard
    (h : ∀ c > 0, ∃ (s : ℕ → ℕ) (n : ℕ),
      2 ^ n * c * (n + s n + 1) ^ c <
        complexity interpretation (single ((GapMCSP.yesSet s).slice (2 ^ n)))) :
    ¬ (NP encBits ⊆ PPolyOn encBits) := fun hNP =>
  let ⟨c, hc_pos, hub⟩ := exists_complexity_yesSet_le_of_NP_subset_PPoly hNP
  (h c hc_pos).elim fun s ⟨n, hlb⟩ => (hub s n).not_gt hlb

/-- **Hardness magnification for `MCSP[s]` to `P ≠ NP`**: if for every `c > 0` there exist a
schedule `s` and input arity `n` such that the `2 ^ n`-bit slice of `GapMCSP.yesSet s` requires
more than `2 ^ n * c * (n + s n + 1) ^ c` gates, then `P ≠ NP`.

This follows immediately from `not_NP_subset_PPoly_of_yesSet_hard`
([McKayMurrayWilliams2019, Theorem 1.4, third bullet]) and `P ⊆ P/poly` (`P_subset_PPolyOn`). -/
theorem P_ne_NP_of_yesSet_hard
    (h : ∀ c > 0, ∃ (s : ℕ → ℕ) (n : ℕ),
      2 ^ n * c * (n + s n + 1) ^ c <
        complexity interpretation (single ((GapMCSP.yesSet s).slice (2 ^ n)))) :
    P encBits ≠ NP encBits :=
  fun hEq => not_NP_subset_PPoly_of_yesSet_hard h (hEq ▸ P_subset_PPolyOn)

/-- **Hardness magnification for `MCSP[n ^ k]` against `NP ⊆ P/poly`**
[McKayMurrayWilliams2019, Theorem 1.4, third bullet]: if for some `k` and every `c > 0`, there is
`n` such that the `2 ^ n`-bit slice of `GapMCSP.yesSet (fun m => m ^ k)` requires more than
`2 ^ n * c * (n + 1) ^ c` gates, then `NP ⊄ P/poly`.

Relative to the paper's statement, this specializes `search-MCSP^A[s]` to decision `GapMCSP.yesSet`
(`MCSP[n ^ k]`), sets `A = ∅`, uses fan-in-2 De Morgan circuits counting all gates, and assumes a
size-only lower bound rather than a combined size-and-depth lower bound. -/
theorem not_NP_subset_PPoly_of_yesSet_pow_hard (k : ℕ)
    (h : ∀ c > 0, ∃ n : ℕ,
      2 ^ n * c * (n + 1) ^ c <
        complexity interpretation (single ((GapMCSP.yesSet fun m => m ^ k).slice (2 ^ n)))) :
    ¬ (NP encBits ⊆ PPolyOn encBits) := fun hNP =>
  let ⟨c, hc_pos, hub⟩ := exists_complexity_yesSet_pow_le_of_NP_subset_PPoly hNP k
  (h c hc_pos).elim fun n hlb => (hub n).not_gt hlb

/-- **Hardness magnification for `MCSP[n ^ k]` to `P ≠ NP`**: if for some `k` and every `c > 0`,
there is `n` such that the `2 ^ n`-bit slice of `GapMCSP.yesSet (fun m => m ^ k)` requires more
than `2 ^ n * c * (n + 1) ^ c` gates, then `P ≠ NP`.

This follows immediately from `not_NP_subset_PPoly_of_yesSet_pow_hard`
([McKayMurrayWilliams2019, Theorem 1.4, third bullet]) and `P ⊆ P/poly` (`P_subset_PPolyOn`). -/
theorem P_ne_NP_of_yesSet_pow_hard (k : ℕ)
    (h : ∀ c > 0, ∃ n : ℕ,
      2 ^ n * c * (n + 1) ^ c <
        complexity interpretation (single ((GapMCSP.yesSet fun m => m ^ k).slice (2 ^ n)))) :
    P encBits ≠ NP encBits :=
  fun hEq => not_NP_subset_PPoly_of_yesSet_pow_hard k h (hEq ▸ P_subset_PPolyOn)

end Cslib.MCSP
