/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.SecondOrder.Alternation
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Fagin.Ordered.Verifier
import CslibFrontier.Foundations.ModelTheory.Basic
import CslibFrontier.Logics.FirstOrder.Encoding.PowerBound
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FirstOrder.Simp
import CslibFrontier.Tactic.PolyTime

/-!
# Stockmeyer's theorem: second-order logic captures the polynomial hierarchy (`SO = PH`)

Stockmeyer's descriptive-complexity characterization of the polynomial hierarchy
[Stockmeyer][Stockmeyer1976], [Immerman, Chapter 7][Immerman1999], extending Fagin's theorem
(`k = 1`) level by level to every `k ≥ 1` and to full second-order logic:

* **Ordered queries (`Cslib.Logic.SO.Ordered`):** for every finite relational vocabulary `v` and
  every `k ≥ 1`, an ordered query `K : FO.Ordered.Query L` is `Σ_k^1`-definable (resp.
  `Π_k^1`-definable) if and only if `K.encodedLanguage v ∈ SigmaP k encStructure` (resp.
  `PiP k encStructure`). Consequently,
  `Ordered.SODefinable K ↔ K.encodedLanguage v ∈ PH encStructure`.
* **Unordered finite structures (`Cslib.Logic.SO`):** for every finite relational vocabulary `v`
  and every `k ≥ 1`, a class `K` of finite structures is `Σ_k^1`-definable (resp. `Π_k^1`-definable)
  if and only if `K` is isomorphism-closed and `v.queryLanguage K ∈ SigmaP k encStructure` (resp.
  `PiP k encStructure`). Consequently,
  `SO.Definable K ↔ IsoClosed K ∧ v.queryLanguage K ∈ PH encStructure`.

## Proof architecture

1. **Verifier direction (`Σ_k^1 ⊆ Σ_k^P`, `Π_k^1 ⊆ Π_k^P` for all `k : ℕ`):** by recursion on
   `Φ : SO.PrefixSentence L q k`, each relation-quantifier block is serialized by a fixed
   polynomial-length certificate block (`ESO.Sentence.Layout`) using the original input length `N`.
   The alternating verifier slices the concatenated certificate string into `k` blocks in polynomial
   time, materializes the expanded `EncodedStructure`, and runs the native first-order logspace
   model checker (`Vocabulary.queryLanguage_mem_L` / `FO.Ordered.queryLanguage_mem_L`).
2. **Converse direction (`Σ_k^P ⊆ Σ_k^1`, `Π_k^P ⊆ Π_k^1` for all `k ≥ 1`, exact level
   preservation):** given `k ≥ 1` certificate polynomials `ps` and a deterministic polynomial-time
   verifier `V`, we pad all `k` certificate blocks uniformly to `L = uLen ^ D` (where
   `uLen = |frame (encStructure a)| = 2 * N + 1`), wrap `V` in a deterministic polynomial-time
   machine `tm` that extracts the `k` actual prefixes of lengths `ps[j].eval N`, and work on the
   power structure `(Fin B, v.powerStructure a B)` for `B = a.card ^ d`.
   Each certificate block `j < k` is quantified as an unconstrained unary relation `W_j` on `Fin B`.
   In the innermost block `k - 1`, we co-quantify `W_{k-1}` together with auxiliary relations for
   `v.layoutMatrix`, addition and multiplication graphs on `Fin B`, and the deterministic Cook–Levin
   tableau of `tm`. Because a valid layout, arithmetic graph, and computation tableau ALWAYS exist
   for every `(a, W_0, …, W_{k-1})` and uniquely determine `tm`'s final state/output, we assert
   `validMatrix ⊓ acceptMatrix` when the last block is existential and `validMatrix ⟹ acceptMatrix`
   when it is universal—preserving exact alternation depth `k` with zero `+1` loss.

## Main results

* `Cslib.Logic.SO.Ordered.sigmaOneDefinable_iff_encodedLanguage_mem_SigmaP`,
  `Cslib.Logic.SO.Ordered.piOneDefinable_iff_encodedLanguage_mem_PiP`: level-by-level ordered
  Stockmeyer characterization for `k ≥ 1`.
* `Cslib.Logic.SO.Ordered.soDefinable_iff_encodedLanguage_mem_PH`: ordered `SO = PH`.
* `Cslib.Logic.SO.sigmaOneDefinable_iff_isoClosed_and_queryLanguage_mem_SigmaP`,
  `Cslib.Logic.SO.piOneDefinable_iff_isoClosed_and_queryLanguage_mem_PiP`: level-by-level unordered
  Stockmeyer characterization for `k ≥ 1`.
* `Cslib.Logic.SO.definable_iff_isoClosed_and_queryLanguage_mem_PH`: unordered
  `SO = PH ∩ IsoClosed`.

## References

* [L. Stockmeyer, *The polynomial-time hierarchy*][Stockmeyer1976]
* [N. Immerman, *Descriptive Complexity*, Chapter 7][Immerman1999]
* [R. Fagin, *Generalized first-order spectra and polynomial-time recognizable sets*][Fagin1974]
-/

public section

universe u v

namespace Cslib.Logic

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure CategoryTheory
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Feature
open Cslib.Complexity

/-! ### Section 1: Verifier direction (`Σ_k^1 ⊆ Σ_k^P`, `Π_k^1 ⊆ Π_k^P`) -/

section VerifierDirection

open ComputableInPolyTime

/-- Dummy ESO sentence carrying a finite relation-variable family `(ι, arity)` so we can reuse
`ESO.Sentence.Layout` for each block of a `SO.PrefixSentence`. -/
private def blockESO {ι : Type} [Finite ι] (arity : ι → ℕ) :
    ESO.Sentence FirstOrder.Language.empty where
  Var := ι
  arity := arity
  matrix := ⊤

/-- Materialize one relation table from a certificate block using an explicit input-length
parameter `N`. -/
private def witnessTableAt {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) (n N : ℕ) (w : List Bool) (i : ι) : List Bool :=
  (List.range (n ^ arity i)).map fun idx => w.getD (ℓ.position N i idx) false

/-- Append materialized witness tables for a relation block using an explicit input-length
parameter `N`. -/
private def witnessInputAt {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {m : ℕ} (e : Fin m ≃ ι)
    (a : EncodedStructure) (N : ℕ) (w : List Bool) : EncodedStructure :=
  ⟨a.card, a.tables ++ List.ofFn fun j : Fin m => witnessTableAt ℓ a.card N w (e j)⟩

private theorem wellFormed_witnessInputAt_iff {L : Language.{u, v}} (v : Vocabulary L)
    {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {m : ℕ} (e : Fin m ≃ ι)
    (a : EncodedStructure) (N : ℕ) (w : List Bool) :
    (v.sum (ESO.varLanguage.vocabulary arity e)).WellFormed (witnessInputAt ℓ e a N w) ↔
      v.WellFormed a :=
  (Vocabulary.wellFormed_sum_iff v (ESO.varLanguage.vocabulary arity e)
    a.card a.tables _ List.length_ofFn).trans <| and_iff_left
    ⟨List.length_ofFn, fun j : Fin m => by
      change ((List.ofFn fun k : Fin m => witnessTableAt ℓ a.card N w (e k)).getD j []).length =
        a.card ^ arity (e j)
      simp [witnessTableAt]⟩

private theorem decode_witnessInputAt {L : Language.{u, v}} [L.IsRelational] (v : Vocabulary L)
    {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {m : ℕ} (e : Fin m ≃ ι)
    (a : EncodedStructure) (N : ℕ) (w : List Bool) (ha : v.WellFormed a) :
    (v.sum (ESO.varLanguage.vocabulary arity e)).decode (witnessInputAt ℓ e a N w) =
      @sumStructure L (ESO.varLanguage arity) (Fin a.card) (v.decode a)
        (ESO.varLanguage.structure (ℓ.certRel a.card N w)) := by
  refine FirstOrder.Language.Structure.ext_of_isRelational fun {k} r x => ?_
  change Fin _ → Fin a.card at x
  rcases r with r | ⟨i, rfl⟩
  · exact iff_of_eq (congrArg (fun t => t.getD (tupleIndex x) false = true)
      (Vocabulary.table_sum_inl v (ESO.varLanguage.vocabulary arity e) a.card a.tables _
        ha.1 ⟨k, r⟩))
  · change ((v.sum (ESO.varLanguage.vocabulary arity e)).table (witnessInputAt ℓ e a N w)
        ⟨arity i, Sum.inr ⟨i, rfl⟩⟩).getD (tupleIndex x) false = true ↔ _
    erw [Vocabulary.table_sum_inr v (ESO.varLanguage.vocabulary arity e)
      a.card a.tables _ ha.1 ⟨arity i, ⟨i, rfl⟩⟩]
    change ((List.ofFn _).getD (e.symm i : ℕ) []).getD (tupleIndex x) false = true ↔ _
    rw [List.getD_eq_getElem _ [] (by simp), List.getElem_ofFn, Equiv.apply_symm_apply,
      List.getD_eq_getElem _ _ (by simp [witnessTableAt, tupleIndex_lt])]
    simp only [witnessTableAt, List.getElem_map, List.getElem_range]
    rfl

@[local fun_prop]
private theorem computableInPolyTime_witnessTableAt {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) (i : ι)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n N : γ → ℕ} {w : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => witnessTableAt ℓ (n x) (N x) (w x) i) encIn encBits := by
  polytime [witnessTableAt, ESO.Sentence.Layout.position]

@[local fun_prop]
private theorem computableInPolyTime_witnessInputAt {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {m : ℕ} (e : Fin m ≃ ι)
    {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → EncodedStructure} {N : γ → ℕ} {w : γ → List Bool}
    (ha : ComputableInPolyTime a encIn encStructure)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => witnessInputAt ℓ e (a x) (N x) (w x)) encIn encStructure := by
  polytime [witnessInputAt]

/-- Slice the leading certificate block of length `ℓ.polynomial.eval N`, materialize the expanded
structure, and pass the remaining certificate tail to `V'`. -/
private noncomputable def sliceBlockVerifier {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {m : ℕ} (e : Fin m ≃ ι)
    (V' : (EncodedStructure × ℕ) × List Bool → Bool) :
    (EncodedStructure × ℕ) × List Bool → Bool := fun p =>
  let len := ℓ.polynomial.eval p.1.2
  V' ((witnessInputAt ℓ e p.1.1 p.1.2 (p.2.take len), p.1.2), p.2.drop len)

private theorem computableInPolyTime_sliceBlockVerifier {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {m : ℕ} (e : Fin m ≃ ι)
    {V' : (EncodedStructure × ℕ) × List Bool → Bool}
    (hV'poly : ComputableInPolyTime V' (encProd (encProd encStructure encUnary) encBits) encBool) :
    ComputableInPolyTime (sliceBlockVerifier ℓ e V')
      (encProd (encProd encStructure encUnary) encBits) encBool := by
  polytime [sliceBlockVerifier]

/-- Lift a per-block slice equivalence through one existential or universal `Alternation` quantifier
while rejecting invalid inputs cleanly under both polarities. -/
private theorem alternation_cons_of_slice {ι : Type} [Finite ι] {arity : ι → ℕ}
    (ℓ : ESO.Sentence.Layout (blockESO arity)) {q : Bool} {ps' : List (Polynomial ℕ)}
    {V : (EncodedStructure × ℕ) × List Bool → Bool} {a : EncodedStructure} {N : ℕ}
    (haN : a.card ≤ N) (hNpos : 0 < N) {Valid : Prop}
    {P : Valid → (∀ i, Set (Fin (arity i) → Fin a.card)) → Prop}
    (hslice : ∀ w₁, w₁.length = ℓ.polynomial.eval N →
      (Alternation (!q) (ps'.map fun p => p.eval N) (fun w₂ => V ((a, N), w₁ ++ w₂) = true) ↔
        ∃ hv : Valid, P hv (ℓ.certRel a.card N w₁))) :
    (∃ hv : Valid, match q with | false => ∀ R, P hv R | true => ∃ R, P hv R) ↔
      Alternation q ((ℓ.polynomial :: ps').map fun p => p.eval N)
        (fun w => V ((a, N), w) = true) := by
  by_cases hval : Valid <;> cases q <;>
    simp only [hval, exists_true_left, List.map_cons, alternation_false_cons,
      alternation_true_cons] at hslice ⊢
  · exact ⟨fun h w₁ hw₁ => (hslice w₁ hw₁).2 (h _), fun h R =>
      let ⟨w₁, hw₁, hrel⟩ := ℓ.exists_certificate haN hNpos R
      hrel ▸ (hslice w₁ hw₁).1 (h w₁ hw₁)⟩
  · exact ⟨fun ⟨R, hR⟩ =>
      let ⟨w₁, hw₁, hrel⟩ := ℓ.exists_certificate haN hNpos R
      ⟨w₁, hw₁, (hslice w₁ hw₁).2 (hrel.symm ▸ hR)⟩,
      fun ⟨w₁, hw₁, h⟩ => ⟨_, (hslice w₁ hw₁).1 h⟩⟩
  · exact ⟨fun ⟨h, _⟩ => h.elim, fun h =>
      ((hslice (List.replicate (ℓ.polynomial.eval N) false) List.length_replicate).1
        (h _ List.length_replicate)).1.elim⟩
  · exact ⟨fun ⟨h, _⟩ => h.elim, fun ⟨w₁, hw₁, h⟩ => ((hslice w₁ hw₁).1 h).1.elim⟩

/-- Reorder the witness and numeric vocabularies in the canonical ordered language. -/
private def orderedSwapMap (L : Language.{u, v}) (R : Language.{0, 0}) :
    (FO.Ordered.language L).sum R →ᴸ FO.Ordered.language (L.sum R) where
  onFunction _
    | .inl (.inl f) => .inl (.inl f)
    | .inl (.inr f) => .inr f
    | .inr f => .inl (.inr f)
  onRelation _
    | .inl (.inl r) => .inl (.inl r)
    | .inl (.inr r) => .inr r
    | .inr r => .inl (.inr r)

private instance orderedSwapMap_isExpansionOn (L : Language.{u, v}) (R : Language.{0, 0})
    (M : Type*) [L.Structure M] [R.Structure M] [FO.Ordered.numericLanguage.Structure M] :
    (orderedSwapMap L R).IsExpansionOn M where
  map_onFunction f _ := by rcases f with (f | f) | f <;> rfl
  map_onRelation r _ := by rcases r with (r | r) | r <;> rfl

/-- Either `L` (when `ord = false`) or `FO.Ordered.language L` (when `ord = true`). -/
private abbrev optOrderedLang (L : Language.{u, v}) : Bool → Language.{u, v}
  | false => L
  | true => FO.Ordered.language L

/-- Move a newly quantified relation vocabulary across the optional numeric vocabulary. -/
private def optOrderedStep {L : Language.{u, v}} {R : Language.{0, 0}} :
    (ord : Bool) → {q : Bool} → {k : ℕ} →
    SO.PrefixSentence ((optOrderedLang L ord).sum R) q k →
    SO.PrefixSentence (optOrderedLang (L.sum R) ord) q k
  | false, _, _, ψ => ψ
  | true, _, _, ψ => ψ.onLHom (orderedSwapMap L R)

/-- Realization predicate for unordered (`ord = false`) or ordered (`ord = true`) prefix sentences
on an `EncodedStructure`. -/
private abbrev optOrderedRealize {L : Language.{u, v}} [L.IsRelational] (v : Vocabulary L) :
    (ord : Bool) → {q : Bool} → {k : ℕ} →
    SO.PrefixSentence (optOrderedLang L ord) q k → EncodedStructure → Prop
  | false, _, _, Φ, a => v.WellFormed a ∧ (letI := v.decode a; Φ.Realize (Fin a.card))
  | true, _, _, Φ, a => v.WellFormed a ∧ ∃ hn : 2 ≤ a.card,
      letI : Fact (2 ≤ a.card) := ⟨hn⟩
      letI := v.decode a
      Φ.Realize (Fin a.card)

/-- Unified recursive alternating verifier construction for unordered (`ord = false`) and ordered
(`ord = true`) `SO.PrefixSentence`s. -/
private theorem exists_alternatingVerifier_aux :
    (ord : Bool) → {L : Language.{u, v}} → [L.IsRelational] → {q : Bool} → {k : ℕ} →
    (Φ : SO.PrefixSentence (optOrderedLang L ord) q k) → (v : Vocabulary L) →
    ∃ (ps : List (Polynomial ℕ)) (V : (EncodedStructure × ℕ) × List Bool → Bool),
      ps.length = k ∧
      ComputableInPolyTime V (encProd (encProd encStructure encUnary) encBits) encBool ∧
      ∀ (a : EncodedStructure) (N : ℕ), a.card ≤ N → 0 < N →
        (optOrderedRealize v ord Φ a ↔
          Alternation q (ps.map fun p => p.eval N) fun w => V ((a, N), w) = true)
  | false, L, _, q, _, .nil φ, v => by
    obtain ⟨f, hf, hdec⟩ := L_subset_P (v.queryLanguage_mem_L φ)
    refine ⟨[], fun p => f p.1.1, rfl, by polytime, fun a _ _ _ => ?_⟩
    rw [List.map_nil, alternation_nil, ← hdec a, Vocabulary.mem_queryLanguage]
    rfl
  | true, L, _, q, _, .nil φ, v => by
    obtain ⟨f, hf, hdec⟩ := L_subset_P (FO.Ordered.queryLanguage_mem_L v φ)
    refine ⟨[], fun p => f p.1.1, rfl, by polytime, fun a _ _ _ => ?_⟩
    rw [List.map_nil, alternation_nil, ← hdec a, FO.Ordered.queryLanguage]
    rfl
  | ord, L, _, q, _, .cons (ι := ι) hfin arity ψ, v => by
    classical
    have := hfin
    let ℓ : ESO.Sentence.Layout (blockESO arity) := Classical.choice inferInstance
    let e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
    let v' := v.sum (ESO.varLanguage.vocabulary arity e)
    obtain ⟨ps', V', hps', hV'poly, hV'⟩ :=
      exists_alternatingVerifier_aux ord (optOrderedStep ord ψ) v'
    refine ⟨ℓ.polynomial :: ps', sliceBlockVerifier ℓ e V', by simp [hps'],
      computableInPolyTime_sliceBlockVerifier ℓ e hV'poly, fun a N haN hNpos => ?_⟩
    have hrew w₁ (hw₁ : w₁.length = ℓ.polynomial.eval N) :
        Alternation (!q) (ps'.map fun p => p.eval N)
            (fun w₂ => sliceBlockVerifier ℓ e V' ((a, N), w₁ ++ w₂) = true) ↔
          optOrderedRealize v' ord (optOrderedStep ord ψ) (witnessInputAt ℓ e a N w₁) :=
      (show (fun w₂ => sliceBlockVerifier ℓ e V' ((a, N), w₁ ++ w₂) = true) =
          (fun w₂ => V' ((witnessInputAt ℓ e a N w₁, N), w₂) = true) from funext fun _ => by
            simp only [sliceBlockVerifier, List.take_left' hw₁, List.drop_left' hw₁]).symm ▸
        (hV' (witnessInputAt ℓ e a N w₁) N haN hNpos).symm
    cases ord
    · cases q <;> exact exists_prop.symm.trans <| alternation_cons_of_slice ℓ haN hNpos
        (Valid := v.WellFormed a)
        (P := fun _ R => letI := v.decode a; letI := ESO.varLanguage.structure (arity := arity) R;
          ψ.Realize (Fin a.card))
        fun w₁ hw₁ => (hrew w₁ hw₁).trans <| by
          dsimp only [optOrderedRealize, optOrderedStep]
          rw [wellFormed_witnessInputAt_iff, ← exists_prop]
          exact exists_congr fun ha => iff_of_eq <| congrArg
            (@SO.PrefixSentence.Realize _ _ _ ψ (Fin a.card))
            (decode_witnessInputAt v ℓ e a N w₁ ha)
    · cases q <;>
        exact Iff.trans ⟨fun ⟨ha, hn, h⟩ => ⟨⟨ha, hn⟩, h⟩, fun ⟨⟨ha, hn⟩, h⟩ => ⟨ha, hn, h⟩⟩ <|
        alternation_cons_of_slice ℓ haN hNpos (Valid := v.WellFormed a ∧ 2 ≤ a.card)
          (P := fun hv R => letI : Fact (2 ≤ a.card) := ⟨hv.2⟩; letI := v.decode a;
            letI := ESO.varLanguage.structure (arity := arity) R; ψ.Realize (Fin a.card))
          fun w₁ hw₁ => (hrew w₁ hw₁).trans <| by
            dsimp only [optOrderedRealize]
            rw [wellFormed_witnessInputAt_iff]
            have heq (ha : v.WellFormed a) (hn : 2 ≤ a.card) :=
              let _ : Fact (2 ≤ a.card) := ⟨hn⟩
              let _ := v.decode a
              let _ := ESO.varLanguage.structure (arity := arity) (ℓ.certRel a.card N w₁)
              (iff_of_eq <| congrArg
                (@SO.PrefixSentence.Realize _ _ _ (optOrderedStep true ψ) (Fin a.card)) <|
                congrArg (fun s => @sumStructure _ _ (Fin a.card) s
                  (inferInstance : FO.Ordered.numericLanguage.Structure (Fin a.card)))
                  (decode_witnessInputAt v ℓ e a N w₁ ha)).trans
                (ψ.realize_onLHom (orderedSwapMap L (ESO.varLanguage arity)) (Fin a.card))
            exact ⟨fun ⟨ha, hn, h⟩ => ⟨⟨ha, hn⟩, (heq ha hn).1 h⟩,
              fun ⟨⟨ha, hn⟩, h⟩ => ⟨ha, hn, (heq ha hn).2 h⟩⟩

private theorem queryLanguage_mem_of_prefixSentence {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {q : Bool} {k : ℕ} {K : Set (Bundled.{0} L.Structure)}
    (Φ : SO.PrefixSentence L q k)
    (hΦ : ∀ (M : Bundled.{0} L.Structure) [Finite M], M ∈ K ↔ Φ.Realize M) :
    ∃ (ps : List (Polynomial ℕ)) (V : EncodedStructure × List Bool → Bool),
      ps.length = k ∧
      ComputableInPolyTime V (encProd encStructure encBits) encBool ∧
      IsAlternatingVerifier encStructure q ps V (v.queryLanguage K) := by
  obtain ⟨ps, V, hps, hVpoly, hV⟩ := exists_alternatingVerifier_aux false Φ v
  refine ⟨ps, fun p => V ((p.1, (encStructure p.1).length), p.2), hps, by polytime, fun a => ?_⟩
  have : Finite (v.decoded a) := inferInstanceAs (Finite (Fin a.card))
  rw [Vocabulary.mem_queryLanguage, and_congr_right fun _ => hΦ (v.decoded a)]
  exact hV a (encStructure a).length (card_le_length_encStructure a)
    (by enc_len [encStructure_apply, encStructureFields])

/-- Every `Σ_k^1`-definable class of finite structures has its query language in `Σ_k^P`. -/
theorem SO.SigmaOneDefinable.queryLanguage_mem_SigmaP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} {K : Set (Bundled.{0} L.Structure)}
    (hK : SO.SigmaOneDefinable k K) :
    v.queryLanguage K ∈ SigmaP k encStructure :=
  hK.elim fun Φ hΦ => queryLanguage_mem_of_prefixSentence v Φ hΦ

/-- Every `Π_k^1`-definable class of finite structures has its query language in `Π_k^P`. -/
theorem SO.PiOneDefinable.queryLanguage_mem_PiP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} {K : Set (Bundled.{0} L.Structure)}
    (hK : SO.PiOneDefinable k K) :
    v.queryLanguage K ∈ PiP k encStructure :=
  hK.elim fun Φ hΦ => queryLanguage_mem_of_prefixSentence v Φ hΦ

/-- Every second-order definable class of finite structures has its query language in `PH`. -/
theorem SO.Definable.queryLanguage_mem_PH {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {K : Set (Bundled.{0} L.Structure)} (hK : SO.Definable K) :
    v.queryLanguage K ∈ PH encStructure :=
  ((SO.definable_iff_exists_sigmaOneDefinable K).1 hK).elim fun k hk =>
    SigmaP_subset_PH k (hk.queryLanguage_mem_SigmaP v)

/-! #### Ordered verifier direction -/

private theorem ordered_encodedLanguage_mem_of_prefixSentence {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {q : Bool} {k : ℕ} {K : FO.Ordered.Query L}
    (Φ : SO.PrefixSentence (FO.Ordered.language L) q k)
    (hΦ : ∀ M : FO.Ordered.Structure L, M ∈ K ↔ Φ.Realize M) :
    ∃ (ps : List (Polynomial ℕ)) (V : EncodedStructure × List Bool → Bool),
      ps.length = k ∧
      ComputableInPolyTime V (encProd encStructure encBits) encBool ∧
      IsAlternatingVerifier encStructure q ps V (K.encodedLanguage v) := by
  obtain ⟨ps, V, hps, hVpoly, hV⟩ := exists_alternatingVerifier_aux true Φ v
  refine ⟨ps, fun p => V ((p.1, (encStructure p.1).length), p.2), hps, by polytime, fun a => ?_⟩
  rw [(Set.ext hΦ : K = {M : FO.Ordered.Structure L | Φ.Realize M})]
  exact hV a (encStructure a).length (card_le_length_encStructure a)
    (by enc_len [encStructure_apply, encStructureFields])

/-- Every ordered `Σ_k^1`-definable query has its encoded language in `Σ_k^P`. -/
theorem SO.Ordered.SigmaOneDefinable.encodedLanguage_mem_SigmaP {L : Language.{u, v}}
    [L.IsRelational] (v : Vocabulary L) {k : ℕ} {K : FO.Ordered.Query L}
    (hK : SO.Ordered.SigmaOneDefinable k K) :
    K.encodedLanguage v ∈ SigmaP k encStructure :=
  hK.elim fun Φ hΦ => ordered_encodedLanguage_mem_of_prefixSentence v Φ hΦ

/-- Every ordered `Π_k^1`-definable query has its encoded language in `Π_k^P`. -/
theorem SO.Ordered.PiOneDefinable.encodedLanguage_mem_PiP {L : Language.{u, v}}
    [L.IsRelational] (v : Vocabulary L) {k : ℕ} {K : FO.Ordered.Query L}
    (hK : SO.Ordered.PiOneDefinable k K) :
    K.encodedLanguage v ∈ PiP k encStructure :=
  hK.elim fun Φ hΦ => ordered_encodedLanguage_mem_of_prefixSentence v Φ hΦ

/-- Every ordered second-order definable query has its encoded language in `PH`. -/
theorem SO.Ordered.SODefinable.encodedLanguage_mem_PH {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {K : FO.Ordered.Query L} (hK : SO.Ordered.SODefinable K) :
    K.encodedLanguage v ∈ PH encStructure :=
  ((SO.Ordered.soDefinable_iff_exists_sigmaOneDefinable K).1 hK).elim fun k hk =>
    SigmaP_subset_PH k (hk.encodedLanguage_mem_SigmaP v)

end VerifierDirection

/-! ### Section 2: Arithmetic, padding, and deterministic tableau formulas on `Fin B` -/

section ArithmeticAndTableau

/-- Application of a ternary relation symbol to three free variables. -/
private def rel₃ {L' : Language.{0, 0}} {V : Type*} (r : L'.Relations 3) (u v w : V) :
    L'.Formula V :=
  Relations.formula r fun i : Fin 3 => .var (match i with | 0 => u | 1 => v | 2 => w)

private theorem realize_rel₃ {L' : Language.{0, 0}} {M : Type*} [L'.Structure M]
    {V : Type*} (env : V → M) (r : L'.Relations 3) (u v w : V) :
    (rel₃ r u v w).Realize env ↔ RelMap r ![env u, env v, env w] := by
  simp only [rel₃, Formula.Realize]
  refine iff_of_eq (congrArg (RelMap r) (funext fun i => ?_))
  fin_cases i <;> rfl

/-- First-order sentence uniquely characterizing the addition graph `x + y = z` on `Fin B`. -/
private noncomputable def addSentence {L' : Language.{0, 0}}
    (lt : L'.Relations 2) (addRel : L'.Relations 3) : L'.Sentence :=
  FO.closeAll (Fin 3) (FO.isZero lt 1 ⟹ (rel₃ addRel 0 1 2 ⇔ FO.varEq 2 0)) ⊓
  FO.closeAll (Fin 4) (FO.succ lt 1 2 ⟹
    (rel₃ addRel 0 2 3 ⇔
      Formula.iExs (Fin 1) (FO.succ lt (.inr 0) (.inl 3) ⊓ rel₃ addRel (.inl 0) (.inl 1) (.inr 0))))

private theorem realize_addSentence_iff {L' : Language.{0, 0}} {B : ℕ} [L'.Structure (Fin B)]
    {lt : L'.Relations 2} (hlt : ∀ x : Fin 2 → Fin B, RelMap lt x ↔ x 0 < x 1)
    {addRel : L'.Relations 3} :
    (Fin B ⊨ addSentence lt addRel) ↔
      ∀ x y z : Fin B, RelMap addRel ![x, y, z] ↔ (x : ℕ) + (y : ℕ) = (z : ℕ) := by
  fo_simp [addSentence, realize_rel₃, FO.realize_isZero hlt, FO.realize_succ hlt]
  have hrec (x y z : Fin B) :
      (∃ w : Fin 1 → Fin B, (z : ℕ) = (w 0 : ℕ) + 1 ∧ (x : ℕ) + (y : ℕ) = (w 0 : ℕ)) ↔
        (x : ℕ) + ((y : ℕ) + 1) = (z : ℕ) :=
    ⟨fun ⟨_, _⟩ => by omega,
      fun h => ⟨![⟨(x : ℕ) + y, by omega⟩], by simp [← h, Nat.add_assoc], rfl⟩⟩
  refine ⟨fun ⟨hbase, hstep⟩ x ⟨yv, hyv⟩ z => ?_, fun h =>
    ⟨fun v hv => by rw [h, hv, Nat.add_zero, Fin.ext_iff, eq_comm],
      fun v hsucc => by simpa only [h, ← hsucc] using (hrec (v 0) (v 1) (v 3)).symm⟩⟩
  induction yv generalizing z with
  | zero => simpa [Fin.ext_iff, eq_comm] using hbase ![x, ⟨0, hyv⟩, z] rfl
  | succ yv ih =>
    have h1 := hstep ![x, ⟨yv, by omega⟩, ⟨yv + 1, hyv⟩, z] rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    exact h1.trans <| (exists_congr fun w => and_congr_right fun _ => ih (w 0) (by omega)).trans
      (hrec x ⟨yv, by omega⟩ z)

/-- First-order sentence uniquely characterizing the multiplication graph `x * y = z` on `Fin B`,
given `addRel` representing `x + y = z`. -/
private noncomputable def mulSentence {L' : Language.{0, 0}}
    (lt : L'.Relations 2) (addRel mulRel : L'.Relations 3) : L'.Sentence :=
  FO.closeAll (Fin 3) (FO.isZero lt 1 ⟹ (rel₃ mulRel 0 1 2 ⇔ FO.isZero lt 2)) ⊓
  FO.closeAll (Fin 4) (FO.succ lt 1 2 ⟹
    (rel₃ mulRel 0 2 3 ⇔
      Formula.iExs (Fin 1)
        (rel₃ mulRel (.inl 0) (.inl 1) (.inr 0) ⊓ rel₃ addRel (.inr 0) (.inl 0) (.inl 3))))

private theorem realize_mulSentence_iff {L' : Language.{0, 0}} {B : ℕ} [L'.Structure (Fin B)]
    {lt : L'.Relations 2} (hlt : ∀ x : Fin 2 → Fin B, RelMap lt x ↔ x 0 < x 1)
    {addRel mulRel : L'.Relations 3}
    (hadd : ∀ x y z : Fin B, RelMap addRel ![x, y, z] ↔ (x : ℕ) + (y : ℕ) = (z : ℕ)) :
    (Fin B ⊨ mulSentence lt addRel mulRel) ↔
      ∀ x y z : Fin B, RelMap mulRel ![x, y, z] ↔ (x : ℕ) * (y : ℕ) = (z : ℕ) := by
  fo_simp [mulSentence, realize_rel₃, FO.realize_isZero hlt, FO.realize_succ hlt, hadd]
  have hrec (x y z : Fin B) :
      (∃ w : Fin 1 → Fin B, (x : ℕ) * (y : ℕ) = (w 0 : ℕ) ∧ (w 0 : ℕ) + (x : ℕ) = (z : ℕ)) ↔
        (x : ℕ) * ((y : ℕ) + 1) = (z : ℕ) :=
    ⟨fun ⟨_, _⟩ => by
        rw [Nat.mul_succ]
        omega,
      fun h => ⟨![⟨(x : ℕ) * y, by
        rw [Nat.mul_succ] at h
        omega⟩], rfl, by simp [← h, Nat.mul_succ]⟩⟩
  refine ⟨fun ⟨hbase, hstep⟩ x ⟨yv, hyv⟩ z => ?_, fun h =>
    ⟨fun v hv => by rw [h, hv, Nat.mul_zero, eq_comm],
      fun v hsucc => by simpa only [h, ← hsucc] using (hrec (v 0) (v 1) (v 3)).symm⟩⟩
  induction yv generalizing z with
  | zero => simpa [eq_comm] using hbase ![x, ⟨0, hyv⟩, z] rfl
  | succ yv ih =>
    have h1 := hstep ![x, ⟨yv, by omega⟩, ⟨yv + 1, hyv⟩, z] rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    exact h1.trans <| (exists_congr fun (w : Fin 1 → Fin B) =>
      and_congr_left' (ih (w 0) (by omega))).trans (hrec x ⟨yv, by omega⟩ z)

/-- First-order formula expressing `(vX : ℕ) = c` on `Fin B` for a fixed constant `c < B`. -/
private noncomputable def constEqFormula {L' : Language.{0, 0}} (lt : L'.Relations 2) :
    (c : ℕ) → {V : Type*} → V → L'.Formula V
  | 0, _, vX => FO.isZero lt vX
  | c + 1, _, vX =>
    Formula.iExs (Fin 1) (constEqFormula lt c (.inr 0) ⊓ FO.succ lt (.inr 0) (.inl vX))

private theorem realize_constEqFormula {L' : Language.{0, 0}} {B : ℕ} [L'.Structure (Fin B)]
    {lt : L'.Relations 2} (hlt : ∀ x : Fin 2 → Fin B, RelMap lt x ↔ x 0 < x 1) :
    ∀ {c : ℕ}, c < B → ∀ {V : Type*} (env : V → Fin B) (vX : V),
      (constEqFormula lt c vX).Realize env ↔ (env vX : ℕ) = c
  | 0, _, _, env, vX => FO.realize_isZero hlt env vX
  | c + 1, hc, _, env, vX => by
    fo_simp [constEqFormula, FO.realize_succ hlt]
    simp only [realize_constEqFormula hlt (by omega : c < B), Sum.elim_inr]
    exact ⟨fun ⟨_, h1, h2⟩ => by omega, fun h => ⟨![⟨c, by omega⟩], rfl, by simpa using h⟩⟩

/-- First-order formula expressing `(vY : ℕ) = (vX : ℕ) ^ D` on `Fin B`. -/
private noncomputable def powFormula {L' : Language.{0, 0}}
    (lt : L'.Relations 2) (mulRel : L'.Relations 3) :
    (D : ℕ) → {V : Type*} → V → V → L'.Formula V
  | 0, _, _, vY => constEqFormula lt 1 vY
  | D + 1, _, vX, vY =>
    Formula.iExs (Fin 1)
      (powFormula lt mulRel D (.inl vX) (.inr 0) ⊓ rel₃ mulRel (.inr 0) (.inl vX) (.inl vY))

private theorem realize_powFormula {L' : Language.{0, 0}} {B : ℕ} [L'.Structure (Fin B)]
    {lt : L'.Relations 2} (hlt : ∀ x : Fin 2 → Fin B, RelMap lt x ↔ x 0 < x 1)
    {mulRel : L'.Relations 3}
    (hmul : ∀ x y z : Fin B, RelMap mulRel ![x, y, z] ↔ (x : ℕ) * (y : ℕ) = (z : ℕ))
    (hB1 : 1 < B) :
    ∀ {D : ℕ} {V : Type*} (env : V → Fin B) (vX vY : V),
      1 ≤ (env vX : ℕ) → (env vX : ℕ) ^ D < B →
      ((powFormula lt mulRel D vX vY).Realize env ↔ (env vY : ℕ) = (env vX : ℕ) ^ D)
  | 0, _, env, _, vY, _, _ => by
    simpa only [powFormula, pow_zero] using realize_constEqFormula hlt hB1 env vY
  | D + 1, _, env, vX, vY, hx1, hxpow => by
    have hxD : (env vX : ℕ) ^ D < B := (Nat.pow_le_pow_right hx1 (Nat.le_succ D)).trans_lt hxpow
    fo_simp [powFormula, realize_rel₃, hmul]
    exact ⟨fun ⟨w, h1, h2⟩ => h2 ▸ pow_succ (env vX : ℕ) D ▸ congrArg (· * _)
        ((realize_powFormula hlt hmul hB1 (Sum.elim env w) (.inl vX) (.inr 0) hx1 hxD).1 h1),
      fun hy => ⟨![⟨(env vX : ℕ) ^ D, hxD⟩],
        (realize_powFormula hlt hmul hB1 (Sum.elim env _) (.inl vX) (.inr 0) hx1 hxD).2 rfl,
        by simpa [← pow_succ] using hy.symm⟩⟩

/-- First-order sentence forcing `endPos` to hold solely of `uLen + k * uLen ^ D`. -/
private noncomputable def fixedEndPosSentence {L' : Language.{0, 0}}
    (lt : L'.Relations 2) (addRel mulRel : L'.Relations 3)
    (uLen endPos : L'.Relations 1) (k D : ℕ) : L'.Sentence :=
  FO.closeAll (Fin 1) (
    FO.rel₁ endPos 0 ⇔
      Formula.iExs (Fin 4) (
        FO.rel₁ uLen (.inr 0) ⊓
        powFormula lt mulRel D (.inr 0) (.inr 1) ⊓
        constEqFormula lt k (.inr 2) ⊓
        rel₃ mulRel (.inr 2) (.inr 1) (.inr 3) ⊓
        rel₃ addRel (.inr 0) (.inr 3) (.inl 0)))

private theorem realize_fixedEndPosSentence_iff {L' : Language.{0, 0}} {B : ℕ}
    [L'.Structure (Fin B)]
    {lt : L'.Relations 2} (hlt : ∀ x : Fin 2 → Fin B, RelMap lt x ↔ x 0 < x 1)
    {addRel mulRel : L'.Relations 3}
    (hadd : ∀ x y z : Fin B, RelMap addRel ![x, y, z] ↔ (x : ℕ) + (y : ℕ) = (z : ℕ))
    (hmul : ∀ x y z : Fin B, RelMap mulRel ![x, y, z] ↔ (x : ℕ) * (y : ℕ) = (z : ℕ))
    {uLen endPos : L'.Relations 1} {uL k D : ℕ}
    (hB1 : 1 < B) (hu1 : 1 ≤ uL) (hk1 : 1 ≤ k) (hkB : k < B)
    (hbound : uL + k * uL ^ D < B)
    (huLen : ∀ z : Fin B, RelMap uLen ![z] ↔ (z : ℕ) = uL) :
    (Fin B ⊨ fixedEndPosSentence lt addRel mulRel uLen endPos k D) ↔
      ∀ z : Fin B, RelMap endPos ![z] ↔ (z : ℕ) = uL + k * uL ^ D := by
  have huL_pow_lt : uL ^ D < B := (Nat.le_mul_of_pos_left _ hk1).trans_lt (by omega)
  fo_simp [fixedEndPosSentence, realize_rel₃, hadd, hmul, huLen]
  refine Iff.trans ⟨fun h z => h ![z], fun h v =>
      (show v = ![v 0] from funext fun i => (Subsingleton.elim i 0).symm ▸ rfl).symm ▸ h (v 0)⟩
    (forall_congr' fun z => iff_congr Iff.rfl ⟨fun ⟨w, ⟨⟨⟨⟨hu, hpow⟩, hck⟩, hkl⟩, hsum⟩⟩ => ?_,
      fun hz => ?_⟩)
  · rw [realize_powFormula hlt hmul hB1 (Sum.elim ![z] w) (.inr 0) (.inr 1)
      (by simpa [hu] using hu1) (by simpa [hu] using huL_pow_lt)] at hpow
    rw [realize_constEqFormula hlt hkB] at hck
    simp only [Sum.elim_inr, Matrix.cons_val_zero] at hpow hck hsum
    rw [← hsum, hu, ← hkl, hck, hpow, hu]
  · let w : Fin 4 → Fin B :=
      ![⟨uL, by omega⟩, ⟨uL ^ D, huL_pow_lt⟩, ⟨k, hkB⟩, ⟨k * uL ^ D, by omega⟩]
    exact ⟨w, ⟨⟨⟨⟨rfl, (realize_powFormula hlt hmul hB1 (Sum.elim ![z] w) (.inr 0) (.inr 1)
      (by simpa [w] using hu1) (by simpa [w] using huL_pow_lt)).2 rfl⟩,
      (realize_constEqFormula hlt hkB (Sum.elim ![z] w) (.inr 2)).2 rfl⟩, rfl⟩,
      by simpa [w] using hz.symm⟩⟩

/-- First-order sentence forcing `certBit` on `(uLen, uLen + k * uLen ^ D]` to hold the
concatenation of the `k` length-`uLen ^ D` bit strings read from `W 0, …, W (k - 1)`. -/
private noncomputable def certBitMatchSentence {L' : Language.{0, 0}} {k : ℕ}
    (lt : L'.Relations 2) (addRel mulRel : L'.Relations 3)
    (uLen certBit : L'.Relations 1) (W : Fin k → L'.Relations 1) (D : ℕ) : L'.Sentence :=
  Formula.iInf fun j : Fin k =>
    FO.closeAll (Fin 7) (
      (FO.rel₁ uLen 0 ⊓
        powFormula lt mulRel D 0 1 ⊓
        constEqFormula lt j.val 2 ⊓
        rel₃ mulRel 2 1 3 ⊓
        rel₃ addRel 0 3 4 ⊓
        FO.succ lt 4 5 ⊓
        FO.lt lt 6 1) ⟹
      Formula.iAlls (Fin 1) (
        rel₃ addRel (.inl 5) (.inl 6) (.inr 0) ⟹
          (FO.rel₁ certBit (.inr 0) ⇔ FO.rel₁ (W j) (.inl 6))))

/-! #### List-flattening helpers for uniform-width blocks -/

private theorem length_flatten_finRange {k L : ℕ} (f : Fin k → List Bool)
    (hf : ∀ i, (f i).length = L) :
    ((List.finRange k).map f).flatten.length = k * L := by
  rw [List.length_flatten, List.map_map,
    show (List.length ∘ f) = fun _ => L from funext hf]
  simp

private theorem getElem?_flatten_finRange {k L : ℕ} (f : Fin k → List Bool)
    (hf : ∀ i, (f i).length = L) (j : Fin k) {t : ℕ} (ht : t < L) :
    ((List.finRange k).map f).flatten[j.val * L + t]? = (f j)[t]? := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.map_map]
    have hpre := length_flatten_finRange (f ∘ Fin.castSucc) fun i => hf i.castSucc
    refine Fin.lastCases (by rw [Fin.val_last, List.getElem?_append_right (by omega), hpre,
      Nat.add_sub_cancel_left]) (fun i => ?_) j
    have : i.val * L + L ≤ k * L := by simpa [Nat.add_mul] using Nat.mul_le_mul_right L i.isLt
    rw [Fin.val_castSucc, List.getElem?_append_left (by omega)]
    exact ih (f ∘ Fin.castSucc) (fun m => hf m.castSucc) i

private theorem drop_take_flatten_finRange {k L : ℕ} (f : Fin k → List Bool)
    (hf : ∀ i, (f i).length = L) (j : Fin k) {m : ℕ} (hm : m ≤ L) :
    (((List.finRange k).map f).flatten.drop (j.val * L)).take m = (f j).take m := by
  have hlen := length_flatten_finRange f hf
  have hkj : j.val * L + L ≤ k * L := by simpa [Nat.add_mul] using Nat.mul_le_mul_right L j.isLt
  refine List.ext_getElem (by
      simp only [List.length_take, List.length_drop, hlen, hf j]
      omega)
    fun t ht₁ ht₂ => ?_
  have ht_m : t < m := by
    simp only [List.length_take, hf j] at ht₂
    omega
  rw [← Option.some_inj, ← List.getElem?_eq_getElem ht₁, ← List.getElem?_eq_getElem ht₂,
    List.getElem?_take_of_lt ht_m, List.getElem?_drop,
    getElem?_flatten_finRange f hf j (ht_m.trans_le hm), List.getElem?_take_of_lt ht_m]

/-- Read a length-`m` bit string from a unary predicate on `Fin B`. -/
private noncomputable def wordOfUnary {B : ℕ} (S : Set (Fin 1 → Fin B)) (m : ℕ) : List Bool :=
  (List.range m).map fun t => by
    classical
    exact decide (∃ h : t < B, ![⟨t, h⟩] ∈ S)

private theorem length_wordOfUnary {B : ℕ} (S : Set (Fin 1 → Fin B)) (m : ℕ) :
    (wordOfUnary S m).length = m := by
  simp [wordOfUnary]

private theorem getElem?_wordOfUnary {B : ℕ} (S : Set (Fin 1 → Fin B)) {m t : ℕ}
    (ht : t < m) (htB : t < B) :
    (wordOfUnary S m)[t]? = some true ↔ ![⟨t, htB⟩] ∈ S := by
  classical
  simp [wordOfUnary, ht, htB]

private theorem take_wordOfUnary {B : ℕ} (S : Set (Fin 1 → Fin B)) {m L : ℕ} (hm : m ≤ L) :
    (wordOfUnary S L).take m = wordOfUnary S m :=
  List.ext_getElem (by simp [wordOfUnary, hm]) fun _ _ _ => by simp [wordOfUnary]

private theorem exists_unary_of_word {B m : ℕ} (hmB : m ≤ B) (w : List Bool) (hw : w.length = m) :
    ∃ S : Set (Fin 1 → Fin B), wordOfUnary S m = w := by
  refine ⟨{x | w[(x 0 : ℕ)]? = some true},
    List.ext_getElem (by simp [wordOfUnary, hw]) fun t h1 h2 => ?_⟩
  rw [length_wordOfUnary] at h1
  simp [wordOfUnary, show t < B by omega, List.getElem?_eq_getElem h2]

/-- Concatenation of `k` uniform length-`L` bit blocks read from unary predicates `W`. -/
private noncomputable def packedWord {B k : ℕ} (W : Fin k → Set (Fin 1 → Fin B)) (L : ℕ) :
    List Bool :=
  ((List.finRange k).map fun j => wordOfUnary (W j) L).flatten

private theorem length_packedWord {B k : ℕ} (W : Fin k → Set (Fin 1 → Fin B)) (L : ℕ) :
    (packedWord W L).length = k * L :=
  length_flatten_finRange _ fun j => length_wordOfUnary (W j) L

private theorem realize_certBitMatchSentence_iff {L' : Language.{0, 0}} {B k : ℕ}
    [L'.Structure (Fin B)]
    {lt : L'.Relations 2} (hlt : ∀ x : Fin 2 → Fin B, RelMap lt x ↔ x 0 < x 1)
    {addRel mulRel : L'.Relations 3}
    (hadd : ∀ x y z : Fin B, RelMap addRel ![x, y, z] ↔ (x : ℕ) + (y : ℕ) = (z : ℕ))
    (hmul : ∀ x y z : Fin B, RelMap mulRel ![x, y, z] ↔ (x : ℕ) * (y : ℕ) = (z : ℕ))
    {uLen certBit : L'.Relations 1} {W : Fin k → L'.Relations 1} {uL D : ℕ}
    (hB1 : 1 < B) (hu1 : 1 ≤ uL) (hk1 : 1 ≤ k) (hkB : k < B)
    (hbound : uL + k * uL ^ D + 1 < B)
    (huLen : ∀ z : Fin B, RelMap uLen ![z] ↔ (z : ℕ) = uL) :
    (Fin B ⊨ certBitMatchSentence lt addRel mulRel uLen certBit W D) ↔
      ∀ p : Fin B, uL < (p : ℕ) → (p : ℕ) ≤ uL + k * uL ^ D →
        (RelMap certBit ![p] ↔
          (packedWord (fun j => {x : Fin 1 → Fin B | RelMap (W j) x})
            (uL ^ D))[(p : ℕ) - 1 - uL]? = some true) := by
  set L := uL ^ D
  have hLpos : 0 < L := Nat.pow_pos (by omega)
  have hLB : L < B := (Nat.le_mul_of_pos_left _ hk1).trans_lt (by omega)
  have hpack (j : Fin k) {t : ℕ} (ht : t < L) (htB : t < B) :
      (packedWord (fun m => {x : Fin 1 → Fin B | RelMap (W m) x}) L)[j.val * L + t]? = some true ↔
        RelMap (W j) ![(⟨t, htB⟩ : Fin B)] := by
    rw [packedWord, getElem?_flatten_finRange _ (fun _ => length_wordOfUnary _ _) j ht,
      getElem?_wordOfUnary _ ht htB]
    rfl
  rw [certBitMatchSentence, Sentence.Realize, Formula.realize_iInf]
  change (∀ j : Fin k, Fin B ⊨ FO.closeAll (Fin 7) _) ↔ _
  fo_simp [realize_rel₃, hadd, hmul, huLen, FO.realize_succ hlt, FO.realize_lt hlt, Fin.lt_def]
  constructor
  · intro h p hlo hhi
    let idx := (p : ℕ) - 1 - uL
    let j : Fin k := ⟨idx / L, Nat.div_lt_of_lt_mul (Nat.mul_comm k L ▸ (by omega : idx < k * L))⟩
    have ht_lt : idx % L < L := Nat.mod_lt idx hLpos
    have hidx_eq : j.val * L + idx % L = idx := by
      simpa [j, Nat.mul_comm] using Nat.div_add_mod idx L
    let v : Fin 7 → Fin B :=
      ![⟨uL, by omega⟩, ⟨L, hLB⟩, ⟨j.val, by omega⟩,
        ⟨j.val * L, (Nat.mul_le_mul_right L j.isLt.le).trans_lt (by omega)⟩,
        ⟨uL + j.val * L, by omega⟩, ⟨uL + j.val * L + 1, by omega⟩, ⟨idx % L, by omega⟩]
    simpa only [Matrix.cons_val_zero, hidx_eq] using (h j v
      ⟨⟨⟨⟨⟨⟨rfl, (realize_powFormula hlt hmul hB1 v 0 1
          (by simpa [v] using hu1) (by simpa [v] using hLB)).2 rfl⟩,
        (realize_constEqFormula hlt (by omega) v 2).2 rfl⟩, rfl⟩, rfl⟩, rfl⟩, ht_lt⟩
      ![p] (by simpa [v] using (by omega : uL + j.val * L + 1 + idx % L = (p : ℕ)))).trans
        (hpack j ht_lt (by omega)).symm
  · intro h j v ⟨⟨⟨⟨⟨⟨hu, hpow⟩, hcj⟩, hjl⟩, hu_jl⟩, hbase⟩, ht⟩ p hp
    rw [realize_powFormula hlt hmul hB1 v 0 1 (by simpa [hu] using hu1)
      (by simpa [hu] using hLB), hu] at hpow
    rw [realize_constEqFormula hlt (by omega)] at hcj
    have : (v 3 : ℕ) = j.val * L := by rw [← hjl, hcj, hpow]
    have hkj : (j.val + 1) * L ≤ k * L := Nat.mul_le_mul_right L j.isLt
    rw [Nat.add_mul, Nat.one_mul] at hkj
    rw [h (p 0) (by omega) (by omega),
      show (p 0 : ℕ) - 1 - uL = j.val * L + (v 6 : ℕ) by omega]
    exact hpack j (by omega) (v 6).isLt

end ArithmeticAndTableau

/-! ### Section 3: Exact-level `PH` power sentence and Stockmeyer converse -/

section ConverseDirection

open ComputableInPolyTime

/-- Language obtained by adjoining `r` unary witness relation symbols to `L₀`. -/
private def witnessStack (L₀ : Language.{0, 0}) : ℕ → Language.{0, 0}
  | 0 => L₀
  | r + 1 => (witnessStack L₀ r).sum (ESO.varLanguage (fun _ : Unit => 1))

private def liftWitnessStack (L₀ : Language.{0, 0}) : (r : ℕ) → L₀ →ᴸ witnessStack L₀ r
  | 0 => LHom.id L₀
  | r + 1 => LHom.sumInl.comp (liftWitnessStack L₀ r)

private def witnessStackSym (L₀ : Language.{0, 0}) :
    {r : ℕ} → Fin r → (witnessStack L₀ r).Relations 1
  | r + 1, j =>
    if h : j.val < r then Sum.inl (witnessStackSym L₀ ⟨j.val, h⟩) else Sum.inr ⟨(), rfl⟩

@[instance_reducible]
private def witnessStackStructure {L₀ : Language.{0, 0}} {M : Type} [s : L₀.Structure M] :
    {r : ℕ} → (Fin r → Set (Fin 1 → M)) → (witnessStack L₀ r).Structure M
  | 0, _ => s
  | r + 1, W =>
    @sumStructure _ _ M (witnessStackStructure (fun i => W i.castSucc))
      (ESO.varLanguage.structure (fun _ : Unit => W (Fin.last r)))

private theorem liftWitnessStack_isExpansionOn {L₀ : Language.{0, 0}} {M : Type}
    [s : L₀.Structure M] :
    ∀ {r : ℕ} (W : Fin r → Set (Fin 1 → M)),
      @LHom.IsExpansionOn _ _ (liftWitnessStack L₀ r) M s (witnessStackStructure W)
  | 0, _ => @LHom.id_isExpansionOn _ M s
  | _ + 1, W =>
    let ih := liftWitnessStack_isExpansionOn (L₀ := L₀) (fun i => W i.castSucc)
    @LHom.IsExpansionOn.mk _ _ _ M s (witnessStackStructure W) ih.map_onFunction ih.map_onRelation

private theorem relMap_witnessStackSym {L₀ : Language.{0, 0}} {M : Type} [L₀.Structure M] :
    ∀ {r : ℕ} (W : Fin r → Set (Fin 1 → M)) (j : Fin r) (x : Fin 1 → M),
      (witnessStackStructure W).RelMap (witnessStackSym L₀ j) x ↔ x ∈ W j
  | _ + 1, W, j, x => Fin.lastCases (by
      simp only [witnessStackSym, Fin.val_last, lt_irrefl, ↓reduceDIte]
      rfl) (fun i => by
      simp only [witnessStackSym, Fin.val_castSucc, i.isLt, ↓reduceDIte]
      exact relMap_witnessStackSym (fun m => W m.castSucc) i x) j

/-- Auxiliary relation variables co-quantified in the innermost block `k` together with the final
witness relation `W_k`. -/
private abbrev AuxVar (count m : ℕ) (State : Type) : Type :=
  Bool ⊕ Vocabulary.LayoutVar count ⊕ (Unit ⊕ Unit) ⊕ FO.TableauVar m State

private def auxArity (count m : ℕ) (State : Type) : AuxVar count m State → ℕ
  | .inl _ => 1
  | .inr (.inl l) => Vocabulary.layoutArity count l
  | .inr (.inr (.inl _)) => 3
  | .inr (.inr (.inr t)) => FO.tableauArity m State t

/-- The variable family of the innermost block: the final unary witness `W_k` plus `AuxVar`. -/
private abbrev LastVar (count m : ℕ) (State : Type) : Type :=
  Unit ⊕ AuxVar count m State

private def lastArity (count m : ℕ) (State : Type) : LastVar count m State → ℕ :=
  Sum.elim (fun _ => 1) (auxArity count m State)

private abbrev LastRel (count m : ℕ) (State : Type) (B : ℕ) : Type :=
  ∀ idx : LastVar count m State, Set (Fin (lastArity count m State idx) → Fin B)

section PowerPHSentence

variable {L : Language.{u, v}} (v : Vocabulary L) {m : ℕ} {State : Type}

/-- Matrix language of the innermost block after `k` outer witness relations. -/
private abbrev phMatrixLanguage (k : ℕ) : Language.{0, 0} :=
  (witnessStack v.powerLanguage k).sum (ESO.varLanguage (lastArity v.count m State))

private def phLt (k : ℕ) : (phMatrixLanguage v (m := m) (State := State) k).Relations 2 :=
  Sum.inl ((liftWitnessStack v.powerLanguage k).onRelation v.powerLt)

private def phULen (k : ℕ) : (phMatrixLanguage v (m := m) (State := State) k).Relations 1 :=
  Sum.inr ⟨.inr (.inl true), rfl⟩

private def phUBit (k : ℕ) : (phMatrixLanguage v (m := m) (State := State) k).Relations 1 :=
  Sum.inr ⟨.inr (.inl false), rfl⟩

private def phAdd (k : ℕ) : (phMatrixLanguage v (m := m) (State := State) k).Relations 3 :=
  Sum.inr ⟨.inr (.inr (.inr (.inl (.inl ())))), rfl⟩

private def phMul (k : ℕ) : (phMatrixLanguage v (m := m) (State := State) k).Relations 3 :=
  Sum.inr ⟨.inr (.inr (.inr (.inl (.inr ())))), rfl⟩

private def phWitnessSym (k : ℕ) (j : Fin (k + 1)) :
    (phMatrixLanguage v (m := m) (State := State) k).Relations 1 :=
  if h : j.val < k then Sum.inl (witnessStackSym v.powerLanguage ⟨j.val, h⟩)
  else Sum.inr ⟨.inl (), rfl⟩

/-- Homomorphism embedding `v.layoutMatrixLanguage` into `phMatrixLanguage`. -/
private def layoutToPH (k : ℕ) :
    v.layoutMatrixLanguage →ᴸ phMatrixLanguage v (m := m) (State := State) k where
  onFunction _ f := by rcases f with (f | f) | f <;> exact isEmptyElim f
  onRelation _ r := match r with
    | .inl (.inl r) => Sum.inl ((liftWitnessStack v.powerLanguage k).onRelation r)
    | .inl (.inr r) => Sum.inr ⟨.inr (.inl r.val), r.property⟩
    | .inr r => Sum.inr ⟨.inr (.inr (.inl r.val)), r.property⟩

/-- `FO.TableauRels` bundle inside `phMatrixLanguage`. -/
private def phTableauRels (k : ℕ) :
    FO.TableauRels (phMatrixLanguage v (m := m) (State := State) k) m State where
  lt := phLt v k
  uLen := phULen v k
  uBit := phUBit v k
  endPos := Sum.inr ⟨.inr (.inr (.inr (.inr (.inl (.inl ()))))), rfl⟩
  certBit := Sum.inr ⟨.inr (.inr (.inr (.inr (.inl (.inr (.inl ())))))), rfl⟩
  state q := Sum.inr ⟨.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inl q))))))), rfl⟩
  out o := Sum.inr ⟨.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr o))))))), rfl⟩
  inPos := Sum.inr ⟨.inr (.inr (.inr (.inr (.inr (.inl ()))))), rfl⟩
  headPos i := Sum.inr ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))), rfl⟩
  headNeg i := Sum.inr ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))), rfl⟩
  cellPos i s :=
    Sum.inr ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, s))))))))), rfl⟩
  cellNeg i s :=
    Sum.inr ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i, s))))))))), rfl⟩

private theorem realize_layoutToPH {a : EncodedStructure} {B k : ℕ}
    (W_prev : Fin k → Set (Fin 1 → Fin B))
    (R_last : ∀ idx : LastVar v.count m State, Set (Fin (lastArity v.count m State idx) → Fin B)) :
    (letI := v.powerStructure a B;
      letI := witnessStackStructure (L₀ := v.powerLanguage) W_prev;
      letI := ESO.varLanguage.structure R_last;
      Fin B ⊨ (layoutToPH v (m := m) (State := State) k).onSentence v.layoutMatrix) ↔
    (letI := v.powerStructure a B;
      letI := ESO.varLanguage.structure (arity := fun _ : Bool => 1)
        fun b => R_last (.inr (.inl b));
      letI := ESO.varLanguage.structure (arity := Vocabulary.layoutArity v.count)
        fun l => R_last (.inr (.inr (.inl l)));
      Fin B ⊨ v.layoutMatrix) := by
  let _ := v.powerStructure a B
  let _ := ESO.varLanguage.structure (arity := fun _ : Bool => 1) fun b => R_last (.inr (.inl b))
  let _ := ESO.varLanguage.structure (arity := Vocabulary.layoutArity v.count)
    fun l => R_last (.inr (.inr (.inl l)))
  let _ := witnessStackStructure (L₀ := v.powerLanguage) W_prev
  let _ := ESO.varLanguage.structure R_last
  exact @LHom.realize_onSentence _ _ (Fin B) _ _ (layoutToPH v k)
    ⟨fun f _ => by rcases f with (f | f) | f <;> exact isEmptyElim f, fun r x => by
      rcases r with (r | r) | r <;> first | rfl | exact
        (@liftWitnessStack_isExpansionOn _ _ (v.powerStructure a B) _ W_prev).map_onRelation r x⟩
    v.layoutMatrix

private theorem relMap_phLt {a : EncodedStructure} {B k : ℕ}
    (W_prev : Fin k → Set (Fin 1 → Fin B))
    (R_last : ∀ idx : LastVar v.count m State, Set (Fin (lastArity v.count m State idx) → Fin B))
    (x : Fin 2 → Fin B) :
    letI := v.powerStructure a B
    letI := witnessStackStructure (L₀ := v.powerLanguage) W_prev
    letI := ESO.varLanguage.structure R_last
    RelMap (phLt v (m := m) (State := State) k) x ↔ x 0 < x 1 :=
  iff_of_eq ((@liftWitnessStack_isExpansionOn _ _ (v.powerStructure a B) _ W_prev).map_onRelation
    v.powerLt x)

private theorem setOf_relMap_phWitnessSym {B k : ℕ}
    (W_prev : Fin k → Set (Fin 1 → Fin B)) (R_last : LastRel v.count m State B)
    [v.powerLanguage.Structure (Fin B)] :
    letI := witnessStackStructure (L₀ := v.powerLanguage) W_prev
    letI := ESO.varLanguage.structure R_last
    (fun j : Fin (k + 1) => {x : Fin 1 → Fin B |
      RelMap (phWitnessSym v (m := m) (State := State) k j) x}) =
      (Fin.snoc W_prev (R_last (.inl ())) : Fin (k + 1) → Set (Fin 1 → Fin B)) := by
  let _ := witnessStackStructure (L₀ := v.powerLanguage) W_prev
  let _ := ESO.varLanguage.structure R_last
  exact funext fun j => Set.ext fun x => Fin.lastCases (by
      simp only [Set.mem_ofPred_eq, phWitnessSym, Fin.val_last, lt_irrefl, ↓reduceDIte, Fin.snoc]
      rfl) (fun i => by
      simp only [Set.mem_ofPred_eq, phWitnessSym, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.snoc,
        cast_eq]
      exact relMap_witnessStackSym W_prev i x) j

variable [Fintype State] [DecidableEq State] (tm : MultiTapeTM m Bool State)

/-- First-order validity matrix asserting that the auxiliary relations form a valid layout of
`frame (encStructure a)`, exact `+` and `*` graphs on `Fin B`, the exact certificate end position
and bit match with `W_0, …, W_k`, and a valid deterministic computation tableau of `tm`. -/
private noncomputable def phValidMatrix (k D : ℕ) :
    (phMatrixLanguage v (m := m) (State := State) k).Sentence :=
  let r := phTableauRels v (m := m) (State := State) k
  (layoutToPH v k).onSentence v.layoutMatrix ⊓
  addSentence (phLt v k) (phAdd v k) ⊓
  mulSentence (phLt v k) (phAdd v k) (phMul v k) ⊓
  fixedEndPosSentence (phLt v k) (phAdd v k) (phMul v k) (phULen v k) r.endPos (k + 1) D ⊓
  certBitMatchSentence (phLt v k) (phAdd v k) (phMul v k) (phULen v k) r.certBit
    (phWitnessSym v k) D ⊓
  FO.initSentence r tm ⊓
  FO.stepSentence r tm

/-- First-order acceptance matrix checking halting with output `[true]` at time `B - 1`. -/
private noncomputable def phAcceptMatrix (k : ℕ) :
    (phMatrixLanguage v (m := m) (State := State) k).Sentence :=
  FO.acceptSentence (phTableauRels v (m := m) (State := State) k)

/-- Exact deterministic soundness of `phValidMatrix`: any auxiliary assignment satisfying
`phValidMatrix` makes `phAcceptMatrix` agree with `tm` accepting `u ++ packedWord W L` within
`B - 1` steps. -/
private theorem realize_phAccept_iff_of_valid {a : EncodedStructure} (ha : v.WellFormed a)
    {B k D : ℕ} (W_prev : Fin k → Set (Fin 1 → Fin B))
    (R_last : ∀ idx : LastVar v.count m State, Set (Fin (lastArity v.count m State idx) → Fin B))
    (hkB : k + 1 < B)
    (hbound : (delimit (encStructure a)).length +
      (k + 1) * (delimit (encStructure a)).length ^ D + 1 < B)
    (hvalid :
      letI := v.powerStructure a B;
      letI := witnessStackStructure (L₀ := v.powerLanguage) W_prev;
      letI := ESO.varLanguage.structure R_last;
      Fin B ⊨ phValidMatrix v tm k D) :
    let u := delimit (encStructure a);
    let W : Fin (k + 1) → Set (Fin 1 → Fin B) := Fin.snoc W_prev (R_last (.inl ()));
    let w := packedWord W (u.length ^ D);
    (letI := v.powerStructure a B;
      letI := witnessStackStructure (L₀ := v.powerLanguage) W_prev;
      letI := ESO.varLanguage.structure R_last;
      Fin B ⊨ phAcceptMatrix v (m := m) (State := State) k) ↔
      (tm.runFrom (tm.initCfg (u ++ w)) (B - 1)).state = none ∧
      (tm.runFrom (tm.initCfg (u ++ w)) (B - 1)).output = [true] := by
  set u := delimit (encStructure a)
  let W : Fin (k + 1) → Set (Fin 1 → Fin B) := Fin.snoc W_prev (R_last (.inl ()))
  let w := packedWord W (u.length ^ D)
  let _ := v.powerStructure a B
  let _ := witnessStackStructure (L₀ := v.powerLanguage) W_prev
  let _ := ESO.varLanguage.structure R_last
  have hu1 : 1 ≤ u.length := by enc_len [u]
  have hB1 : 1 < B := by omega
  have hlt := relMap_phLt v (a := a) W_prev R_last
  simp only [phValidMatrix, Sentence.realize_inf] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨hlay, hadd⟩, hmul⟩, hend⟩, hcert⟩, hinit⟩, hstep⟩
  have ⟨huLen, huBit⟩ :=
    (v.realize_layoutESOSentence ha (by omega : u.length < B)
      (fun b : Bool => (R_last (.inr (.inl b)) : Set (Fin ((fun _ : Bool => 1) b) → Fin B)))).1
      ⟨fun l => R_last (.inr (.inr (.inl l))), (realize_layoutToPH v W_prev R_last).1 hlay⟩
  have hadd' := (realize_addSentence_iff hlt).1 hadd
  have hmul' := (realize_mulSentence_iff hlt hadd').1 hmul
  have hwlen : w.length = (k + 1) * u.length ^ D := length_packedWord W _
  let r := phTableauRels v (m := m) (State := State) k
  have hI : r.EncodesInput B u w :=
    ⟨hwlen.symm ▸ hbound, huLen, huBit,
      fun z => hwlen.symm ▸ (realize_fixedEndPosSentence_iff hlt hadd' hmul' hB1 hu1
        (by omega : 1 ≤ k + 1) hkB (by omega) huLen).1 hend z,
      fun p hlo hhi => (setOf_relMap_phWitnessSym v W_prev R_last ▸
        (realize_certBitMatchSentence_iff hlt hadd' hmul' hB1 hu1 (by omega : 1 ≤ k + 1)
          hkB hbound huLen).1 hcert) p hlo (by rwa [← hwlen])⟩
  have hAgrees (n : ℕ) (hn : n < B) :
      r.AgreesAt (tm.runFrom (tm.initCfg (u ++ w)) n) ⟨n, hn⟩ := by
    induction n with
    | zero => simpa [runFrom] using (FO.realize_initSentence hlt hB1).1 hinit
    | succ n ih => exact FO.agreesAt_step_of_realize_stepSentence tm hlt hI hstep hn (ih (by omega))
  exact FO.realize_acceptSentence_iff_of_agreesAt (by omega) hlt (hAgrees (B - 1) (by omega))

/-- Always-exists completeness of `phValidMatrix`: for every choice of witnesses `W`, there exists
an auxiliary assignment `R_aux` making `phValidMatrix` hold (regardless of acceptance). -/
private theorem exists_valid_phAux {a : EncodedStructure} (ha : v.WellFormed a)
    {B k D : ℕ} (W_prev : Fin k → Set (Fin 1 → Fin B)) (W_last : Set (Fin 1 → Fin B))
    (hkB : k + 1 < B)
    (hbound : (delimit (encStructure a)).length +
      (k + 1) * (delimit (encStructure a)).length ^ D + 1 < B) :
    ∃ R_aux : ∀ idx : AuxVar v.count m State, Set (Fin (auxArity v.count m State idx) → Fin B),
      letI := v.powerStructure a B;
      letI := witnessStackStructure (L₀ := v.powerLanguage) W_prev;
      letI := ESO.varLanguage.structure (arity := lastArity v.count m State)
        (Sum.rec (fun _ => W_last) R_aux);
      Fin B ⊨ phValidMatrix v tm k D := by
  set u := delimit (encStructure a)
  let W : Fin (k + 1) → Set (Fin 1 → Fin B) := Fin.snoc W_prev W_last
  let w := packedWord W (u.length ^ D)
  let I_in : ∀ b : Bool, Set (Fin ((fun _ : Bool => 1) b) → Fin B) := fun b =>
    if b then {x | (x 0 : ℕ) = u.length} else {x | u[(x 0 : ℕ)]? = some true}
  obtain ⟨R_lay, hlay⟩ :=
    (v.realize_layoutESOSentence ha (by omega : u.length < B) I_in).2
      ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  let R_aux : ∀ idx : AuxVar v.count m State, Set (Fin (auxArity v.count m State idx) → Fin B)
    | .inl b => I_in b
    | .inr (.inl l) => R_lay l
    | .inr (.inr (.inl (.inl ()))) => {x : Fin 3 → Fin B | (x 0 : ℕ) + (x 1 : ℕ) = (x 2 : ℕ)}
    | .inr (.inr (.inl (.inr ()))) => {x : Fin 3 → Fin B | (x 0 : ℕ) * (x 1 : ℕ) = (x 2 : ℕ)}
    | .inr (.inr (.inr t)) => FO.canonicalTableauR tm B u w t
  refine ⟨R_aux, ?_⟩
  let R_last : LastRel v.count m State B := Sum.rec (fun _ => W_last) R_aux
  let _ := v.powerStructure a B
  let _ := witnessStackStructure (L₀ := v.powerLanguage) W_prev
  let _ := ESO.varLanguage.structure R_last
  have hu1 : 1 ≤ u.length := by enc_len [u]
  have hB1 : 1 < B := by omega
  have hlt := relMap_phLt v (a := a) W_prev R_last
  have hwlen : w.length = (k + 1) * u.length ^ D := length_packedWord W _
  have hAgrees (t : Fin B) : (phTableauRels v (m := m) (State := State) k).AgreesAt
      (tm.runFrom (tm.initCfg (u ++ w)) (t : ℕ)) t :=
    ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  simp only [phValidMatrix, Sentence.realize_inf]
  exact ⟨⟨⟨⟨⟨⟨(realize_layoutToPH v W_prev R_last).2 hlay,
    (realize_addSentence_iff hlt).2 fun _ _ _ => Iff.rfl⟩,
    (realize_mulSentence_iff hlt fun _ _ _ => Iff.rfl).2 fun _ _ _ => Iff.rfl⟩,
    (realize_fixedEndPosSentence_iff hlt (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) hB1 hu1
      (by omega : 1 ≤ k + 1) hkB (by omega) fun _ => Iff.rfl).2
      fun _ => hwlen ▸ Iff.rfl⟩,
    (realize_certBitMatchSentence_iff hlt (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) hB1 hu1
      (by omega : 1 ≤ k + 1) hkB hbound fun _ => Iff.rfl).2
      ((setOf_relMap_phWitnessSym v W_prev R_last).symm ▸ fun _ _ _ => Iff.rfl)⟩,
    (FO.realize_initSentence hlt hB1).2 (hAgrees ⟨0, by omega⟩)⟩,
    FO.realize_stepSentence_of_agreesAt tm hlt
      ⟨hwlen.symm ▸ hbound, fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl,
        fun _ _ _ => Iff.rfl⟩ hAgrees⟩

/-- Recursive builder of a `PrefixSentence` with `rem + 1` alternating blocks on
`witnessStack v.powerLanguage acc`, co-quantifying the auxiliary layout/arithmetic/tableau
relations inside the final block `rem = 0` with exact polarity matching. -/
private noncomputable def buildPHPrefix (D : ℕ) :
    (q : Bool) → (rem acc : ℕ) → SO.PrefixSentence (witnessStack v.powerLanguage acc) q (rem + 1)
  | true, 0, acc =>
    .cons inferInstance (lastArity v.count m State)
      (.nil (phValidMatrix v tm acc D ⊓ phAcceptMatrix v acc))
  | false, 0, acc =>
    .cons inferInstance (lastArity v.count m State)
      (.nil (phValidMatrix v tm acc D ⟹ phAcceptMatrix v acc))
  | q, rem + 1, acc =>
    .cons inferInstance (fun _ : Unit => 1) (buildPHPrefix D (!q) rem (acc + 1))

/-- Lift an `Alternation` step through unary-predicate encoding on `Fin B`. -/
private theorem alt_cons_iff_unary {B n : ℕ} (hn : n ≤ B) {q : Bool} {ns : List ℕ}
    {P : List Bool → Prop} :
    (match q with
      | false => ∀ S : Set (Fin 1 → Fin B),
          Alternation (!q) ns fun w => P (wordOfUnary S n ++ w)
      | true => ∃ S : Set (Fin 1 → Fin B),
          Alternation (!q) ns fun w => P (wordOfUnary S n ++ w)) ↔
      Alternation q (n :: ns) P := by
  cases q <;> simp only [alternation_false_cons, alternation_true_cons]
  · exact ⟨fun h w hw => let ⟨S, hS⟩ := exists_unary_of_word hn w hw; hS ▸ h S,
      fun h S => h _ (length_wordOfUnary S n)⟩
  · exact ⟨fun ⟨S, hS⟩ => ⟨_, length_wordOfUnary S n, hS⟩,
      fun ⟨w, hw, h⟩ => let ⟨S, hS⟩ := exists_unary_of_word hn w hw; ⟨S, hS.symm ▸ h⟩⟩

/-- Concatenate the first `acc` certificate blocks read from `W_prev` with lengths `len 0, …`. -/
private noncomputable def prefixWord {B acc : ℕ} (len : ℕ → ℕ)
    (W_prev : Fin acc → Set (Fin 1 → Fin B)) : List Bool :=
  ((List.finRange acc).map fun j => wordOfUnary (W_prev j) (len j)).flatten

private theorem prefixWord_snoc {B acc : ℕ} (len : ℕ → ℕ)
    (W_prev : Fin acc → Set (Fin 1 → Fin B)) (S : Set (Fin 1 → Fin B)) :
    prefixWord len (Fin.snoc W_prev S) = prefixWord len W_prev ++ wordOfUnary S (len acc) := by
  simp only [prefixWord, List.finRange_succ_last, List.map_append, List.map_singleton,
    List.flatten_append, List.flatten_singleton, List.map_map, Function.comp_def,
    Fin.val_castSucc, Fin.val_last, Fin.snoc_last]
  congr 2
  exact List.map_congr_left fun i _ => by simp [Fin.snoc]

private theorem realize_buildPHPrefix {a : EncodedStructure} (ha : v.WellFormed a)
    {B D k : ℕ} (ns : List ℕ) (hns : ns.length = k + 1) (Q : List Bool → Prop)
    (hnsB : ∀ j < k + 1, ns.getD j 0 ≤ B) (hkB : k + 1 < B)
    (hbound : (delimit (encStructure a)).length +
      (k + 1) * (delimit (encStructure a)).length ^ D + 1 < B)
    (hAccept : ∀ (W : Fin (k + 1) → Set (Fin 1 → Fin B)),
      let u := delimit (encStructure a)
      let w := packedWord W (u.length ^ D)
      ((tm.runFrom (tm.initCfg (u ++ w)) (B - 1)).state = none ∧
        (tm.runFrom (tm.initCfg (u ++ w)) (B - 1)).output = [true]) ↔
        Q (prefixWord (fun j => ns.getD j 0) W)) :
    ∀ (rem acc : ℕ) (_ : acc + rem = k) (q : Bool) (W_prev : Fin acc → Set (Fin 1 → Fin B)),
      (letI := v.powerStructure a B;
        letI := witnessStackStructure (L₀ := v.powerLanguage) W_prev;
        (buildPHPrefix v tm D q rem acc).Realize (Fin B)) ↔
        Alternation q (ns.drop acc) fun w => Q (prefixWord (fun j => ns.getD j 0) W_prev ++ w)
  | 0, acc, hlen, q, W_prev => by
    subst hlen
    let _ := v.powerStructure a B
    let _ := witnessStackStructure (L₀ := v.powerLanguage) W_prev
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega),
      ← List.getD_eq_getElem ns 0 (by omega),
      ← alt_cons_iff_unary (hnsB acc (Nat.lt_succ_self _))]
    have h2 (S : Set (Fin 1 → Fin B)) : ∃ R_last : LastRel v.count m State B, R_last (.inl ()) = S ∧
        (letI := ESO.varLanguage.structure R_last; Fin B ⊨ phValidMatrix v tm acc D) :=
      let ⟨R_aux, hv⟩ := exists_valid_phAux v tm ha W_prev S hkB hbound
      ⟨Sum.rec (fun _ => S) R_aux, rfl, hv⟩
    have h1 (R_last : LastRel v.count m State B)
        (hv : letI := ESO.varLanguage.structure R_last; Fin B ⊨ phValidMatrix v tm acc D) :
        (letI := ESO.varLanguage.structure R_last;
          Fin B ⊨ phAcceptMatrix v (m := m) (State := State) acc) ↔
          Q (prefixWord (fun j => ns.getD j 0) W_prev ++
            wordOfUnary (R_last (.inl ())) (ns.getD acc 0)) :=
      (realize_phAccept_iff_of_valid v tm ha W_prev R_last hkB hbound hv).trans <|
        (hAccept (Fin.snoc W_prev (R_last (.inl ())))).trans <|
          iff_of_eq (congrArg Q (prefixWord_snoc _ W_prev (R_last (.inl ()))))
    cases q <;> simp only [buildPHPrefix, SO.PrefixSentence.Realize, alternation_nil,
      List.append_nil, Sentence.realize_imp, Sentence.realize_inf]
    · exact ⟨fun h S => let ⟨R, hR, hv⟩ := h2 S; hR ▸ (h1 R hv).1 (h R hv),
        fun h R hv => (h1 R hv).2 (h _)⟩
    · exact ⟨fun ⟨R, hv, hacc⟩ => ⟨_, (h1 R hv).1 hacc⟩,
        fun ⟨S, hS⟩ => let ⟨R, hR, hv⟩ := h2 S; ⟨R, hv, (h1 R hv).2 (hR.symm ▸ hS)⟩⟩
  | rem + 1, acc, hlen, q, W_prev => by
    let _ := v.powerStructure a B
    let _ := witnessStackStructure (L₀ := v.powerLanguage) W_prev
    rw [List.drop_eq_getElem_cons (by omega), ← List.getD_eq_getElem ns 0 (by omega),
      ← alt_cons_iff_unary (hnsB acc (by omega))]
    have hstep (S : Set (Fin 1 → Fin B)) :
        (@SO.PrefixSentence.Realize _ _ _ (buildPHPrefix v tm D (!q) rem (acc + 1)) (Fin B)
          (@sumStructure _ _ (Fin B) (witnessStackStructure (L₀ := v.powerLanguage) W_prev)
            (ESO.varLanguage.structure (arity := fun _ : Unit => 1) fun _ => S))) ↔
          Alternation (!q) (ns.drop (acc + 1)) fun w =>
            Q (prefixWord (fun j => ns.getD j 0) W_prev ++
              (wordOfUnary S (ns.getD acc 0) ++ w)) := by
      have hW : @sumStructure _ _ (Fin B) (witnessStackStructure (L₀ := v.powerLanguage) W_prev)
            (ESO.varLanguage.structure (arity := fun _ : Unit => 1) fun _ => S) =
          witnessStackStructure (L₀ := v.powerLanguage) (Fin.snoc W_prev S) := by
        dsimp only [witnessStackStructure]
        rw [show (fun i : Fin acc => Fin.snoc (α := fun _ => Set (Fin 1 → Fin B)) W_prev S
            i.castSucc) = W_prev from funext fun i => by simp [Fin.snoc], Fin.snoc_last]
      exact (iff_of_eq (congrArg
          (@SO.PrefixSentence.Realize _ _ _ (buildPHPrefix v tm D (!q) rem (acc + 1)) (Fin B))
          hW)).trans <|
        (realize_buildPHPrefix ha ns hns Q hnsB hkB hbound hAccept rem (acc + 1) (by omega) (!q)
          (Fin.snoc W_prev S)).trans <| by simp_rw [prefixWord_snoc, List.append_assoc]
    cases q <;> simp only [buildPHPrefix, SO.PrefixSentence.Realize]
    · exact ⟨fun h S => (hstep S).1 (h fun _ => S), fun h R =>
        (show R = fun _ => R () from funext fun ⟨⟩ => rfl) ▸ (hstep (R ())).2 (h (R ()))⟩
    · exact ⟨fun ⟨R, hR⟩ => ⟨R (), (hstep (R ())).1 <|
          (show R = fun _ => R () from funext fun ⟨⟩ => rfl) ▸ hR⟩,
        fun ⟨S, hS⟩ => ⟨fun _ => S, (hstep S).2 hS⟩⟩

/-! #### Padded verifier and uniform degree bound -/

private theorem exists_pow_bound_polys (ps : List (Polynomial ℕ)) :
    ∃ D : ℕ, ∀ (j : Fin ps.length) (N : ℕ), 1 ≤ N → ps[j].eval N ≤ (2 * N + 1) ^ D := by
  induction ps with
  | nil => exact ⟨0, fun j => j.elim0⟩
  | cons p ps ih =>
    obtain ⟨D', hD'⟩ := ih
    obtain ⟨c, d, hcd⟩ :=
      polynomiallyBounded_iff_le.mp (show PolynomiallyBounded p.eval by fun_prop)
    refine ⟨max (c + d) D', fun j N hN => Fin.cases ?_ (fun i =>
      (hD' i N hN).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))) j⟩
    exact (hcd N).trans <|
      (Nat.mul_le_mul ((Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left (by omega) c))
        (Nat.pow_le_pow_left (by omega) d)).trans <|
      (pow_add (2 * N + 1) c d).symm ▸ Nat.pow_le_pow_right (by omega) (le_max_left _ _)

/-- Deterministic polynomial-time padded verifier: extracts the `j`-th prefix of length
`ps[j].eval N` from block `j` of a uniformly padded certificate of block width `(2 * N + 1) ^ D`,
concatenates them, and invokes `V`. -/
private def padVerifier (ps : List (Polynomial ℕ)) (D : ℕ)
    (V : EncodedStructure × List Bool → Bool) (p : EncodedStructure × List Bool) : Bool :=
  let N := (encStructure p.1).length
  let L := (2 * N + 1) ^ D
  let w := ((List.finRange ps.length).map fun j =>
    (p.2.drop (j.val * L)).take (ps[j].eval N)).flatten
  V (p.1, w)

private theorem computableInPolyTime_padVerifier (ps : List (Polynomial ℕ)) (D : ℕ)
    {V : EncodedStructure × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encStructure encBits) encBool) :
    ComputableInPolyTime (padVerifier ps D V) (encProd encStructure encBits) encBool := by
  polytime [padVerifier]

private theorem padVerifier_packedWord {ps : List (Polynomial ℕ)} {k D : ℕ}
    (hps : ps.length = k + 1)
    (hD : ∀ (j : Fin ps.length) (N : ℕ), 1 ≤ N → ps[j].eval N ≤ (2 * N + 1) ^ D)
    (V : EncodedStructure × List Bool → Bool) (a : EncodedStructure) {B : ℕ}
    (W : Fin (k + 1) → Set (Fin 1 → Fin B)) :
    padVerifier ps D V (a, packedWord W ((delimit (encStructure a)).length ^ D)) =
      V (a, prefixWord (fun j => (ps.map fun p => p.eval (encStructure a).length).getD j 0) W) := by
  have hN : 1 ≤ (encStructure a).length := by enc_len [encStructure_apply, encStructureFields]
  have hW : ∀ {n} (hn : n = ps.length) (W : Fin n → Set (Fin 1 → Fin B)),
      padVerifier ps D V (a, packedWord W ((2 * (encStructure a).length + 1) ^ D)) =
        V (a, prefixWord
          (fun j => (ps.map fun p => p.eval (encStructure a).length).getD j 0) W) := by
    rintro _ rfl W
    simp only [padVerifier, packedWord, prefixWord]
    refine congrArg (fun l => V (a, l.flatten)) (List.map_congr_left fun j _ => ?_)
    rw [drop_take_flatten_finRange _ (fun i => length_wordOfUnary (W i) _) j (hD j _ hN),
      take_wordOfUnary (W j) (hD j _ hN),
      List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map]
    rfl
  simpa only [length_delimit] using hW hps.symm W

/-- Core power-structure bridge for `PH`: any language of encoded structures verified by `k + 1`
alternating blocks of polarity `q` has a `PrefixSentence v.powerLanguage q (k + 1)` on sufficiently
large canonical power structures `Fin (a.card ^ d)`. -/
private theorem exists_powerPrefixSentence_of_alternatingVerifier {L : Language.{u, v}}
    (v : Vocabulary L) {q : Bool} {k : ℕ} {ps : List (Polynomial ℕ)}
    {V : EncodedStructure × List Bool → Bool} {A : Set EncodedStructure}
    (hps : ps.length = k + 1)
    (hVpoly : ComputableInPolyTime V (encProd encStructure encBits) encBool)
    (hV : IsAlternatingVerifier encStructure q ps V A) :
    ∃ d : ℕ, 1 ≤ d ∧ (∀ i : Fin v.count, v.arity i ≤ d) ∧
      ∃ Ψ : SO.PrefixSentence v.powerLanguage q (k + 1), ∀ a : EncodedStructure,
        v.WellFormed a → 2 ≤ a.card →
        (a ∈ A ↔ letI := v.powerStructure a (a.card ^ d); Ψ.Realize (Fin (a.card ^ d))) := by
  obtain ⟨D, hD⟩ := exists_pow_bound_polys ps
  obtain ⟨t₀, _, ht₀, -, m, State, hfin, tm, htm⟩ :=
    computableInPolyTime_padVerifier ps D hVpoly
  let _ := Fintype.ofFinite State
  classical
  obtain ⟨d, hd, har, hpow⟩ := v.exists_pow_bound
    (fun N => (2 * N + 1) + (k + 1) * (2 * N + 1) ^ D + 1 +
      t₀ ((2 * N + 1) + (k + 1) * (2 * N + 1) ^ D) + (k + 1) + 1) (by fun_prop)
  refine ⟨d, hd, har, buildPHPrefix v tm D q k 0, fun a ha h2 => ?_⟩
  have hB := hpow a ha h2
  have hbound : (delimit (encStructure a)).length +
      (k + 1) * (delimit (encStructure a)).length ^ D + 1 < a.card ^ d := by
    enc_len at hB ⊢
  let ns := ps.map fun p => p.eval (encStructure a).length
  have hns_len : ns.length = k + 1 := by simp [ns, hps]
  have hnsB (j : ℕ) (hj : j < k + 1) : ns.getD j 0 ≤ a.card ^ d := by
    rw [List.getD_eq_getElem ns 0 (by omega)]
    simp only [ns, List.getElem_map]
    exact (hD ⟨j, by omega⟩ _ (by enc_len [encStructure_apply, encStructureFields])).trans <|
      (Nat.le_mul_of_pos_left _ (by omega : 0 < k + 1)).trans (by omega)
  have hAccept (W : Fin (k + 1) → Set (Fin 1 → Fin (a.card ^ d))) :
      let u := delimit (encStructure a)
      let w := packedWord W (u.length ^ D)
      ((tm.runFrom (tm.initCfg (u ++ w)) (a.card ^ d - 1)).state = none ∧
        (tm.runFrom (tm.initCfg (u ++ w)) (a.card ^ d - 1)).output = [true]) ↔
        V (a, prefixWord (fun j => ns.getD j 0) W) = true := by
    set w := packedWord W ((delimit (encStructure a)).length ^ D)
    refine ⟨fun hrun => ?_, fun hacc => ?_⟩
    · have hcomp := (htm (a, w)).1
      rw [encProd_apply, encBits_apply] at hcomp
      have hout := hrun.2
      rw [hcomp.output_eq_of_halted hrun.1, encBool_apply, List.singleton_inj,
        padVerifier_packedWord hps hD V a W] at hout
      exact hout
    · obtain ⟨hhalt, hout⟩ := (htm (a, w)).runFrom_of_le (show t₀ _ ≤ a.card ^ d - 1 from
        (show (encProd encStructure encBits (a, w)).length =
            (2 * (encStructure a).length + 1) + (k + 1) * (2 * (encStructure a).length + 1) ^ D by
          enc_len [w, length_packedWord]).symm ▸ by omega)
      rw [encProd_apply, encBits_apply] at hhalt hout
      rw [padVerifier_packedWord hps hD V a W, hacc, encBool_apply] at hout
      exact ⟨hhalt, hout⟩
  let _ := v.powerStructure a (a.card ^ d)
  exact (hV a).trans <| (by
      simp only [prefixWord, List.finRange_zero, List.map_nil, List.flatten_nil, List.nil_append,
        List.drop_zero] : Alternation q ns (fun w => V (a, w) = true) ↔
      Alternation q (ns.drop 0) fun w =>
        V (a, prefixWord (fun j => ns.getD j 0) Fin.elim0 ++ w) = true).trans
    (realize_buildPHPrefix v tm ha ns hns_len (fun w => V (a, w) = true) hnsB (by omega) hbound
      hAccept k 0 (Nat.zero_add k) q Fin.elim0).symm

end PowerPHSentence

end ConverseDirection

/-! ### Section 4: Headline Stockmeyer (1976) theorems — Ordered and Unordered -/

section PowerPullback

private theorem realize_onPrefixSentence_powerInterpretation {L : Language.{u, v}}
    (v : Vocabulary L) (d : ℕ) (hd : 1 ≤ d) (har : ∀ i : Fin v.count, v.arity i ≤ d)
    (M : Type) [L.Structure M] {n : ℕ} (e : M ≃ Fin n)
    {q : Bool} {k : ℕ} (Ψ : SO.PrefixSentence v.powerLanguage q k) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Unit => 2) (ESO.orderRelOfEquiv e);
      ((v.powerInterpretation d har).onPrefixSentence Ψ).Realize M) ↔
      (letI := v.powerStructure (v.encode M e) (n ^ d);
        Ψ.Realize (Fin (n ^ d))) := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 2) (ESO.orderRelOfEquiv e)
  let _ := v.powerStructure (v.encode M e) (n ^ d)
  rw [(v.powerInterpretation d har).realize_onPrefixSentence Ψ]
  exact Ψ.realize_iff_of_equiv (v.powerEquiv d hd har M e)

end PowerPullback

/-! #### Ordered Stockmeyer (1976) -/

namespace SO.Ordered

/-- Ordered `Σ_1^1` coincides with ordered existential second-order logic
`FO.Ordered.ESODefinable`. -/
theorem sigmaOneDefinable_one_iff_eso {L : Language.{u, v}} {K : FO.Ordered.Query L} :
    SigmaOneDefinable 1 K ↔ FO.Ordered.ESODefinable K :=
  ⟨fun ⟨.cons _ arity (.nil φ), hΦ⟩ => ⟨⟨_, arity, φ⟩, hΦ⟩,
    fun ⟨Φ, hΦ⟩ => ⟨.ofESO Φ, fun M => (hΦ M).trans (PrefixSentence.realize_ofESO Φ M).symm⟩⟩

private theorem of_alternatingVerifier {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {q : Bool} {k : ℕ} (hk : 1 ≤ k) {K : FO.Ordered.Query L}
    {ps : List (Polynomial ℕ)} {V : EncodedStructure × List Bool → Bool}
    (hps : ps.length = k)
    (hVpoly : ComputableInPolyTime V (encProd encStructure encBits) encBool)
    (hV : IsAlternatingVerifier encStructure q ps V (K.encodedLanguage v)) :
    ∃ Φ : PrefixSentence (FO.Ordered.language L) q k,
      ∀ M : FO.Ordered.Structure L, M ∈ K ↔ Φ.Realize M := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨d, hd, har, Ψ, hΨ⟩ :=
    exists_powerPrefixSentence_of_alternatingVerifier v hps hVpoly hV
  refine ⟨(FO.Ordered.strictOrderInterpretation L).onPrefixSentence
    ((v.powerInterpretation d har).onPrefixSentence Ψ), fun M => ?_⟩
  let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 2)
    (ESO.orderRelOfEquiv (Equiv.refl M))
  rw [(FO.Ordered.strictOrderInterpretation L).realize_onPrefixSentence,
    PrefixSentence.realize_iff_of_equiv _ (FO.Ordered.strictOrderEquiv M),
    realize_onPrefixSentence_powerInterpretation v d hd har M (Equiv.refl M) Ψ]
  exact (FO.Ordered.mem_encodedLanguage_encode v K M).symm.trans
    (hΨ (FO.Ordered.encode v M) (v.wellFormed_encode M (Equiv.refl M)) M.size_ge_two)

/-- Every ordered query in `Σ_k^P` (`k ≥ 1`) is `Σ_k^1`-definable over the canonical ordered
language. -/
theorem SigmaOneDefinable.of_encodedLanguage_mem_SigmaP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : FO.Ordered.Query L}
    (hK : K.encodedLanguage v ∈ SigmaP k encStructure) :
    SigmaOneDefinable k K :=
  let ⟨_, _, hps, hVpoly, hV⟩ := hK
  of_alternatingVerifier v hk hps hVpoly hV

/-- Every ordered query in `Π_k^P` (`k ≥ 1`) is `Π_k^1`-definable over the canonical ordered
language. -/
theorem PiOneDefinable.of_encodedLanguage_mem_PiP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : FO.Ordered.Query L}
    (hK : K.encodedLanguage v ∈ PiP k encStructure) :
    PiOneDefinable k K :=
  let ⟨_, _, hps, hVpoly, hV⟩ := hK
  of_alternatingVerifier v hk hps hVpoly hV

/-- **Stockmeyer's Theorem (Ordered Queries, Level-by-Level `Σ_k^1 = Σ_k^P`, `k ≥ 1`)**:
for every finite relational vocabulary `v` and every `k ≥ 1`, an ordered query is
`Σ_k^1`-definable if and only if its source-only encoded language lies in `Σ_k^P`
[Stockmeyer][Stockmeyer1976], [Immerman, Chapter 7][Immerman1999]. -/
theorem sigmaOneDefinable_iff_encodedLanguage_mem_SigmaP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) (K : FO.Ordered.Query L) :
    SigmaOneDefinable k K ↔ K.encodedLanguage v ∈ SigmaP k encStructure :=
  ⟨SigmaOneDefinable.encodedLanguage_mem_SigmaP v,
    SigmaOneDefinable.of_encodedLanguage_mem_SigmaP v hk⟩

/-- **Stockmeyer's Theorem (Ordered Queries, Level-by-Level `Π_k^1 = Π_k^P`, `k ≥ 1`)**:
for every finite relational vocabulary `v` and every `k ≥ 1`, an ordered query is
`Π_k^1`-definable if and only if its source-only encoded language lies in `Π_k^P`
[Stockmeyer][Stockmeyer1976], [Immerman, Chapter 7][Immerman1999]. -/
theorem piOneDefinable_iff_encodedLanguage_mem_PiP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) (K : FO.Ordered.Query L) :
    PiOneDefinable k K ↔ K.encodedLanguage v ∈ PiP k encStructure :=
  ⟨PiOneDefinable.encodedLanguage_mem_PiP v,
    PiOneDefinable.of_encodedLanguage_mem_PiP v hk⟩

/-- **Stockmeyer's Theorem (Ordered Queries, `SO = PH`)**: an ordered query over a finite
relational vocabulary is second-order definable if and only if its source-only encoded language
belongs to the polynomial hierarchy `PH` [Stockmeyer][Stockmeyer1976],
[Immerman, Chapter 7][Immerman1999]. -/
theorem soDefinable_iff_encodedLanguage_mem_PH {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) (K : FO.Ordered.Query L) :
    SODefinable K ↔ K.encodedLanguage v ∈ PH encStructure :=
  ⟨SODefinable.encodedLanguage_mem_PH v, fun hPH =>
    (mem_PH.1 hPH).elim fun k hk =>
      (SigmaOneDefinable.of_encodedLanguage_mem_SigmaP v (Nat.succ_pos k)
        (SigmaP_subset_SigmaP_succ k hk)).toSODefinable⟩

end SO.Ordered

/-! #### Unordered Stockmeyer (1976) -/

namespace SO

private theorem of_alternatingVerifier {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {K : Set (Bundled.{0} L.Structure)} (hK : IsoClosed K)
    {q : Bool} {k : ℕ} (hk : 1 ≤ k) {ps : List (Polynomial ℕ)}
    {V : EncodedStructure × List Bool → Bool}
    (hps : ps.length = k)
    (hVpoly : ComputableInPolyTime V (encProd encStructure encBits) encBool)
    (hV : IsAlternatingVerifier encStructure q ps V (v.queryLanguage K)) :
    ∃ Φ : PrefixSentence L q k,
      ∀ (M : Bundled.{0} L.Structure) [Finite M], M ∈ K ↔ Φ.Realize M := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨d, hd, har, Ψ, hΨ⟩ := exists_powerPrefixSentence_of_alternatingVerifier v hps hVpoly hV
  obtain ⟨φ_small, hsmall⟩ := FO.Definable.inter_card_le_one v hK
  refine ⟨(((v.powerInterpretation d har).onPrefixSentence Ψ).withLinearOrder.andFO
    (Sentence.cardGe L 2)).orFO φ_small, fun M _ => ?_⟩
  rw [PrefixSentence.realize_orFO, PrefixSentence.realize_andFO, FO.realize_cardGe_iff_le_card,
    ← hsmall M]
  have : Nonempty (M ≃ Fin (Nat.card M)) := ⟨Finite.equivFin M⟩
  by_cases h2 : 2 ≤ Nat.card M
  · have heq (e : M ≃ Fin (Nat.card M)) : M ∈ K ↔ _ :=
      (v.mem_queryLanguage_encode hK M e).symm.trans <|
        (hΨ (v.encode M e) (v.wellFormed_encode M e) h2).trans
          (realize_onPrefixSentence_powerInterpretation v d hd har M e Ψ).symm
    have hnot1 : ¬ Nat.card M ≤ 1 := by omega
    have htail (P : Prop) : P ↔ (M ∈ K ∧ Nat.card M ≤ 1) ∨ (2 ≤ Nat.card M ∧ P) :=
      ⟨fun h => Or.inr ⟨h2, h⟩, fun h => h.elim (fun h => absurd h.2 hnot1) And.right⟩
    cases q
    · rw [PrefixSentence.realize_withLinearOrder_false]
      exact ((forall_const _).symm.trans (forall_congr' heq)).trans (htail _)
    · rw [PrefixSentence.realize_withLinearOrder_true]
      exact ((exists_const _).symm.trans (exists_congr heq)).trans (htail _)
  · have hle1 : Nat.card M ≤ 1 := by omega
    exact ⟨fun h => Or.inl ⟨h, hle1⟩, fun h => h.elim And.left fun h => absurd h.1 h2⟩

/-- Every isomorphism-closed class of finite structures whose query language belongs to `Σ_k^P`
(`k ≥ 1`) is `Σ_k^1`-definable. -/
theorem SigmaOneDefinable.of_queryLanguage_mem_SigmaP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : Set (Bundled.{0} L.Structure)}
    (hK : IsoClosed K) (hMem : v.queryLanguage K ∈ SigmaP k encStructure) :
    SigmaOneDefinable k K :=
  let ⟨_, _, hps, hVpoly, hV⟩ := hMem
  of_alternatingVerifier v hK hk hps hVpoly hV

/-- Every isomorphism-closed class of finite structures whose query language belongs to `Π_k^P`
(`k ≥ 1`) is `Π_k^1`-definable. -/
theorem PiOneDefinable.of_queryLanguage_mem_PiP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : Set (Bundled.{0} L.Structure)}
    (hK : IsoClosed K) (hMem : v.queryLanguage K ∈ PiP k encStructure) :
    PiOneDefinable k K :=
  let ⟨_, _, hps, hVpoly, hV⟩ := hMem
  of_alternatingVerifier v hK hk hps hVpoly hV

/-- **Stockmeyer's Theorem (1976, Finite Unordered Structures, `Σ_k^1 = Σ_k^P` for `k ≥ 1`)**:
an isomorphism-closed class of finite structures over a finite relational vocabulary `v` is
`Σ_k^1`-definable if and only if `v.queryLanguage K ∈ Σ_k^P` [Stockmeyer][Stockmeyer1976],
[Immerman, Chapter 7][Immerman1999]. -/
theorem sigmaOneDefinable_iff_queryLanguage_mem_SigmaP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : Set (Bundled.{0} L.Structure)}
    (hK : IsoClosed K) :
    SigmaOneDefinable k K ↔ v.queryLanguage K ∈ SigmaP k encStructure :=
  ⟨SigmaOneDefinable.queryLanguage_mem_SigmaP v,
    SigmaOneDefinable.of_queryLanguage_mem_SigmaP v hk hK⟩

/-- **Stockmeyer's Theorem (1976, Finite Unordered Structures, `Π_k^1 = Π_k^P` for `k ≥ 1`)**:
an isomorphism-closed class of finite structures over a finite relational vocabulary `v` is
`Π_k^1`-definable if and only if `v.queryLanguage K ∈ Π_k^P` [Stockmeyer][Stockmeyer1976],
[Immerman, Chapter 7][Immerman1999]. -/
theorem piOneDefinable_iff_queryLanguage_mem_PiP {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : Set (Bundled.{0} L.Structure)}
    (hK : IsoClosed K) :
    PiOneDefinable k K ↔ v.queryLanguage K ∈ PiP k encStructure :=
  ⟨PiOneDefinable.queryLanguage_mem_PiP v,
    PiOneDefinable.of_queryLanguage_mem_PiP v hk hK⟩

/-- **Stockmeyer's Theorem (1976, Hypothesis-Free Level `Σ_k^1`)**: a class of finite structures
is `Σ_k^1`-definable (`k ≥ 1`) if and only if it is isomorphism-closed and its query language
belongs to `Σ_k^P` [Stockmeyer][Stockmeyer1976], [Immerman, Chapter 7][Immerman1999]. -/
theorem sigmaOneDefinable_iff_isoClosed_and_queryLanguage_mem_SigmaP
    {L : Language.{u, v}} [L.IsRelational] (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k)
    (K : Set (Bundled.{0} L.Structure)) :
    SigmaOneDefinable k K ↔ IsoClosed K ∧ v.queryLanguage K ∈ SigmaP k encStructure :=
  ⟨fun h => ⟨h.isoClosed, h.queryLanguage_mem_SigmaP v⟩,
    fun ⟨hK, hMem⟩ => SigmaOneDefinable.of_queryLanguage_mem_SigmaP v hk hK hMem⟩

/-- **Stockmeyer's Theorem (1976, Hypothesis-Free Level `Π_k^1`)**: a class of finite structures
is `Π_k^1`-definable (`k ≥ 1`) if and only if it is isomorphism-closed and its query language
belongs to `Π_k^P` [Stockmeyer][Stockmeyer1976], [Immerman, Chapter 7][Immerman1999]. -/
theorem piOneDefinable_iff_isoClosed_and_queryLanguage_mem_PiP
    {L : Language.{u, v}} [L.IsRelational] (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k)
    (K : Set (Bundled.{0} L.Structure)) :
    PiOneDefinable k K ↔ IsoClosed K ∧ v.queryLanguage K ∈ PiP k encStructure :=
  ⟨fun h => ⟨h.isoClosed, h.queryLanguage_mem_PiP v⟩,
    fun ⟨hK, hMem⟩ => PiOneDefinable.of_queryLanguage_mem_PiP v hk hK hMem⟩

/-- **Stockmeyer's Theorem (1976, `SO = PH` on Isomorphism-Closed Classes)**: an
isomorphism-closed class of finite structures is second-order definable if and only if its query
language belongs to the polynomial hierarchy `PH` [Stockmeyer][Stockmeyer1976],
[Immerman, Chapter 7][Immerman1999]. -/
theorem definable_iff_queryLanguage_mem_PH {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {K : Set (Bundled.{0} L.Structure)} (hK : IsoClosed K) :
    Definable K ↔ v.queryLanguage K ∈ PH encStructure :=
  ⟨Definable.queryLanguage_mem_PH v, fun hPH =>
    (mem_PH.1 hPH).elim fun k hk =>
      (SigmaOneDefinable.of_queryLanguage_mem_SigmaP v (Nat.succ_pos k) hK
        (SigmaP_subset_SigmaP_succ k hk)).toDefinable⟩

/-- **Stockmeyer's Theorem (1976, Hypothesis-Free `SO = PH ∩ IsoClosed`)**: a class of finite
structures over a finite relational vocabulary is second-order definable if and only if it is
isomorphism-closed and its query language belongs to the polynomial hierarchy `PH`
[Stockmeyer][Stockmeyer1976], [Immerman, Chapter 7][Immerman1999]. -/
theorem definable_iff_isoClosed_and_queryLanguage_mem_PH {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) (K : Set (Bundled.{0} L.Structure)) :
    Definable K ↔ IsoClosed K ∧ v.queryLanguage K ∈ PH encStructure :=
  ⟨fun h => ⟨h.isoClosed, h.queryLanguage_mem_PH v⟩,
    fun ⟨hK, hPH⟩ => (definable_iff_queryLanguage_mem_PH v hK).2 hPH⟩

end SO

end Cslib.Logic
