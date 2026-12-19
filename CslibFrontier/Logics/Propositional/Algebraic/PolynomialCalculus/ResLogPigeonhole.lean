/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.WeakPigeonholeSize
public import CslibFrontier.Logics.Propositional.ResS
import CslibFrontier.Tactic.LinarithCast

/-!
# Simulation of `Res(log)` by depth-four semantic PC and lower bounds for `PHP^{2n}_n`

Proposition 7.15 and Corollary 7.16 of the ECCC preprint TR26-316
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (not peer reviewed).

A **semantic `Res(s)` refutation** (`IsSemanticResSRefutation s φ D`) of a CNF formula `φ` is a
semantic refutation (`Cslib.Logic.PL.IsSemanticRefutation`) whose lines are `s`-DNFs (each term
has list length at most `s`), starting from the initial clauses of `φ`. The symbol size of a line
`d : DNF V` is `DNF.symbolSize d = max 1 (d.map fun t => max 1 t.length).sum`, so every line
contributes at least `1` and at least its number of terms. A syntactic `Res(s)` refutation
(`Cslib.Logic.PL.ResSIsProof`) translates directly to a semantic `Res(s)` refutation with the same
total symbol size (`toSemanticResSRefutation_of_resSIsProof`).

**Proposition 7.15** (`IsSemanticResSRefutation.exists_sigmaPiSigmaPi` and
`IsSemanticResSRefutation.exists_sigmaPiSigmaPi_of_resLog`) simulates semantic `Res(s)` by
semantic `ΣΠΣΠ`-PC over `GF(2)`: each DNF line `D = t₁ ∨ ⋯ ∨ tᵣ` is mapped to the single top
product term `∏ᵢ (1 + ∏_{ℓ ∈ tᵢ} ℓ)` (`dnfToSigmaPiSigmaPi`), which vanishes precisely on the
satisfying assignments of `D`. A term `t` of length at most `s` expands into at most `2 ^ s`
multilinear monomials (`card_support_repr_termPoly_le`), so a semantic `Res(s)` refutation of
symbol size `S` translates to a semantic `ΣΠΣΠ`-PC refutation with at most `S` top product terms
and at most `1 + S * 2 ^ s` distinct bottom monomials. In `Res(log)` (where `s = Nat.clog 2 S`),
`2 ^ s ≤ 2 * S` and hence `max (topProductTerms π).ncard (bottomMonomials π).ncard ≤ 3 * S ^ 2`.

Combining Proposition 7.15 with Theorem 7.14 (`eventually_exp_le_max_sigmaPiSigmaPi_pigeonhole`)
yields **Corollary 7.16** for both semantic `Res(log)` (`eventually_exp_le_resLog_pigeonhole`) and
syntactic `ResSIsProof` (`eventually_exp_le_resSIsProof_pigeonhole`): for every `0 < δ < 1 / 2`
(strictly covering the report's `0 < δ < 1 / 4`) and all sufficiently large `n`, every `Res(log)`
refutation of `PHP^{2n}_n` has symbol size at least `exp (δ (ln n) ^ 2 / ln ln n)`.

## Implementation notes

* **Size accounting vs. circuit-DAG size (Proposition 7.15).** In TR26-316 (p. 60), Proposition
  7.15 bounds the total `ΣΠΣΠ` circuit-DAG size of the simulated refutation by `O(S ^ 2)` where `S`
  is the symbol size of the `Res(log)` refutation (with term width `≤ ⌈log₂ S⌉`). Matching
  `WeakPigeonholeSize.lean` and `ResXorSimulation.lean`, we do not formalize circuit DAGs and
  instead bound `max (topProductTerms π).ncard (bottomMonomials π).ncard ≤ 3 * S ^ 2`, which
  matches the exact quantity lower-bounded by Theorem 7.14
  (`eventually_exp_le_max_sigmaPiSigmaPi_pigeonhole`).
* **Symbol size convention.** `DNF.symbolSize d = max 1 (d.map fun t => max 1 t.length).sum` counts
  each literal once, counts an empty term `[]` as `1`, and counts the empty DNF `⊥` as `1`. Every
  non-empty line therefore contributes at least its term count and at least `1`, so total symbol
  size `S` satisfies `1 ≤ L ≤ S` on any refutation of `L` lines.
* **Sharper exponent range.** Because Theorem 7.14 here holds for all `0 < γ < 1`, Corollary 7.16
  holds for every `0 < δ < 1 / 2` (strictly covering the report's `0 < δ < 1 / 4`).

## Main definitions

* `Cslib.Logic.PL.DNF.symbolSize`: symbol size of a DNF line.
* `Cslib.Logic.PL.SemanticPC.IsSemanticResSRefutation`: semantic `Res(s)` refutation of a CNF.
* `Cslib.Logic.PL.SemanticPC.literalPoly`, `Cslib.Logic.PL.SemanticPC.termPoly`,
  `Cslib.Logic.PL.SemanticPC.dnfToSigmaPiSigmaPi`: encoding a DNF line as a `ΣΠΣΠ` circuit over
  `GF(2)`.

## Main results

* `Cslib.Logic.PL.SemanticPC.IsSemanticResSRefutation.exists_sigmaPiSigmaPi`,
  `Cslib.Logic.PL.SemanticPC.IsSemanticResSRefutation.exists_sigmaPiSigmaPi_of_resLog`:
  **Proposition 7.15** (simulation of semantic `Res(s)` and `Res(log)` by semantic `ΣΠΣΠ`-PC).
* `Cslib.Logic.PL.SemanticPC.toSemanticResSRefutation_of_resSIsProof`: syntactic `ResSIsProof`
  gives a semantic `Res(s)` refutation with equal total symbol size.
* `Cslib.Logic.PL.SemanticPC.eventually_exp_le_resLog_pigeonhole`,
  `Cslib.Logic.PL.SemanticPC.eventually_exp_le_resSIsProof_pigeonhole`: **Corollary 7.16**
  (quasi-polynomial lower bound for semantic and syntactic `Res(log)` refutations of `PHP^{2n}_n`).

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Proposition 7.15 and
  Corollary 7.16 (p. 60)
-/

public section

namespace Cslib.Logic.PL

/-- The **symbol size** of a DNF line: the sum of the sizes of its terms (counting each empty term
as `1`), bounded below by `1` so the empty DNF `⊥` also has size `1`. -/
@[expose] def DNF.symbolSize {V : Type*} (d : DNF V) : ℕ :=
  max 1 (d.map fun t => max 1 t.length).sum

/-- Every DNF line has symbol size at least `1`. -/
theorem DNF.one_le_symbolSize {V : Type*} (d : DNF V) : 1 ≤ d.symbolSize :=
  le_max_left _ _

/-- The number of terms in a DNF line is at most its symbol size. -/
theorem DNF.length_le_symbolSize {V : Type*} (d : DNF V) : d.length ≤ d.symbolSize := by
  have h : d.length ≤ (d.map fun t => max 1 t.length).sum := by
    induction d with
    | nil => simp
    | cons t d ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have : 1 ≤ max 1 t.length := le_max_left _ _
      omega
  exact h.trans (le_max_right _ _)

end Cslib.Logic.PL

namespace Cslib.Logic.PL.SemanticPC

open Finset Filter Module Cslib.BitString Cslib.Logic.PL.PC

/-! ### Semantic `Res(s)` and encoding DNFs as `ΣΠΣΠ` circuits -/

/-- A **semantic `Res(s)` refutation** of a CNF formula `φ`: a semantic refutation whose lines are
`s`-DNFs (every term has length at most `s`), starting from the initial clauses of `φ`. -/
@[expose] def IsSemanticResSRefutation {V : Type*} (s : ℕ) (φ : CNF V) {L : ℕ}
    (D : Fin L → DNF V) : Prop :=
  (∀ j, ∀ t ∈ D j, t.length ≤ s) ∧
    IsSemanticRefutation ((fun c : Clause V => {σ | c.eval σ = true}) '' {c | c ∈ φ})
      fun j => {σ | (D j).eval σ = true}

/-- The indicator function of a literal `l` on the Boolean cube over `GF(2)`: `1` when `l` holds
and `0` otherwise. -/
@[expose] def literalPoly {V : Type*} (l : Literal V) : (V → Bool) → ZMod 2 :=
  fun σ => if l.snd then bitVal (ZMod 2) (σ l.fst) else 1 + bitVal (ZMod 2) (σ l.fst)

/-- The indicator function of a term `t` (conjunction of literals) over `GF(2)`. -/
@[expose] def termPoly {V : Type*} (t : Term V) : (V → Bool) → ZMod 2 :=
  (t.map literalPoly).prod

/-- Encode a DNF line `d` as a single-term `ΣΠΣΠ` circuit `∏_{t ∈ d} (1 + termPoly t)` whose zero
set is precisely the set of satisfying assignments of `d`. -/
@[expose] def dnfToSigmaPiSigmaPi {V : Type*} (d : DNF V) : SigmaPiSigmaPi V :=
  [d.map fun t => 1 + termPoly t]

/-- `literalPoly l σ` equals `1` if `l` holds under `σ` and `0` otherwise. -/
theorem literalPoly_apply {V : Type*} (l : Literal V) (σ : V → Bool) :
    literalPoly l σ = if Literal.eval σ l then 1 else 0 := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases l with ⟨v, b⟩
  cases b <;> cases h : σ v <;> simp [literalPoly, Literal.eval, bitVal, h, h11]

/-- `termPoly t σ` equals `1` if `t` holds under `σ` and `0` otherwise. -/
theorem termPoly_apply {V : Type*} (t : Term V) (σ : V → Bool) :
    termPoly t σ = if t.eval σ then 1 else 0 := by
  induction t with
  | nil => simp [termPoly]
  | cons l t ih =>
    simp only [termPoly, List.map_cons, List.prod_cons, Pi.mul_apply, Term.eval_cons] at ih ⊢
    rw [ih, literalPoly_apply]
    by_cases h1 : Literal.eval σ l = true <;> by_cases h2 : Term.eval σ t = true <;> simp [h1, h2]

/-- `dnfToSigmaPiSigmaPi d` vanishes at `σ` iff `d` evaluates to `true` at `σ`. -/
theorem eval_dnfToSigmaPiSigmaPi_eq_zero_iff {V : Type*} (d : DNF V) (σ : V → Bool) :
    (dnfToSigmaPiSigmaPi d).eval σ = 0 ↔ d.eval σ = true := by
  simp only [dnfToSigmaPiSigmaPi, SigmaPiSigmaPi.eval_cons, SigmaPiSigmaPi.eval_nil, add_zero,
    PiSigmaPi.eval, DNF.eval_eq_true_iff]
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  induction d with
  | nil => simp
  | cons t d ih =>
    simp only [List.map_cons, List.prod_cons, Pi.mul_apply, Pi.add_apply, Pi.one_apply,
      mul_eq_zero, List.mem_cons, exists_eq_or_imp, ih, termPoly_apply]
    cases h : Term.eval σ t <;> simp [h11]

/-! ### Monomial-support bound for terms -/

/-- A term `t` of length `k` expands into at most `2 ^ k` squarefree multilinear monomials over
`GF(2)`. -/
theorem card_support_repr_termPoly_le {V : Type*} [Fintype V] (t : Term V) :
    #((monomialBasis (ZMod 2) V).repr (termPoly t)).support ≤ 2 ^ t.length := by
  classical
  induction t with
  | nil =>
    have h1 : termPoly ([] : Term V) = monomial (ZMod 2) (∅ : Finset V) := by
      funext σ
      simp [termPoly, monomial_apply]
    rw [h1, ← monomialBasis_apply, Basis.repr_self]
    simp
  | cons l t ih =>
    have hprod : termPoly (l :: t) = literalPoly l * termPoly t := by
      simp [termPoly]
    rw [hprod, List.length_cons, pow_succ']
    set g := termPoly t
    have hmul_sub (v : V) :
        ((monomialBasis (ZMod 2) V).repr (monomial (ZMod 2) {v} * g)).support ⊆
          ((monomialBasis (ZMod 2) V).repr g).support.image ({v} ∪ ·) := by
      intro U hU
      obtain ⟨T, hT, rfl⟩ := exists_of_repr_monomial_mul_ne_zero (Finsupp.mem_support_iff.1 hU)
      exact mem_image.2 ⟨T, Finsupp.mem_support_iff.2 hT, rfl⟩
    have hmul_card (v : V) :
        #((monomialBasis (ZMod 2) V).repr (monomial (ZMod 2) {v} * g)).support ≤
          #((monomialBasis (ZMod 2) V).repr g).support :=
      (card_le_card (hmul_sub v)).trans card_image_le
    rcases l with ⟨v, b⟩
    have hbit : (fun σ : V → Bool => bitVal (ZMod 2) (σ v)) = monomial (ZMod 2) {v} := by
      funext σ
      simp [bitVal, monomial_apply]
    cases b
    · have hlit : literalPoly (v, false) * g = g + monomial (ZMod 2) {v} * g := by
        have : literalPoly (v, false) = 1 + monomial (ZMod 2) {v} := by
          funext σ
          simpa [literalPoly] using congrFun hbit σ
        rw [this, add_mul, one_mul]
      rw [hlit, map_add]
      refine ((card_le_card Finsupp.support_add).trans (card_union_le _ _)).trans ?_
      linarith [hmul_card v]
    · have hlit : literalPoly (v, true) * g = monomial (ZMod 2) {v} * g := by
        have : literalPoly (v, true) = monomial (ZMod 2) {v} := by
          funext σ
          simpa [literalPoly] using congrFun hbit σ
        rw [this]
      rw [hlit]
      have hle := hmul_card v
      omega

/-! ### Proposition 7.15: simulation of `Res(s)` and `Res(log)` by semantic `ΣΠΣΠ`-PC -/

/-- The number of distinct bottom monomials generated by translating a family `D` of `s`-DNF lines
into `ΣΠΣΠ` circuits is at most `1 + (∑ j, (D j).symbolSize) * 2 ^ s`. -/
theorem ncard_bottomMonomials_dnfToSigmaPiSigmaPi_le {V : Type*} [Fintype V]
    {s L : ℕ} {D : Fin L → DNF V} (hwidth : ∀ j, ∀ t ∈ D j, t.length ≤ s) :
    (bottomMonomials fun j => dnfToSigmaPiSigmaPi (D j)).ncard ≤
      1 + (∑ j : Fin L, (D j).symbolSize) * 2 ^ s := by
  classical
  let suppSet : Finset (Finset V) :=
    insert ∅ (univ.biUnion fun j : Fin L =>
      (D j).toFinset.biUnion fun t => ((monomialBasis (ZMod 2) V).repr (termPoly t)).support)
  have hsub : bottomMonomials (fun j => dnfToSigmaPiSigmaPi (D j)) ⊆
      (suppSet : Set (Finset V)) := by
    intro S ⟨j, T, hT, p, hp, hrepr⟩
    simp only [dnfToSigmaPiSigmaPi, List.mem_singleton] at hT
    subst hT
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    rw [map_add] at hrepr
    have h1 : (1 : (V → Bool) → ZMod 2) = monomial (ZMod 2) (∅ : Finset V) := by
      funext σ
      simp [monomial_apply]
    have hmem := Finsupp.support_add (Finsupp.mem_support_iff.2 hrepr)
    rw [Finset.mem_union, h1, ← monomialBasis_apply, Basis.repr_self] at hmem
    rcases hmem with h0 | htS
    · have : S = ∅ := by simpa using h0
      exact mem_coe.2 (this ▸ mem_insert_self _ _)
    · refine mem_coe.2 (mem_insert_of_mem (mem_biUnion.2 ⟨j, mem_univ _,
        mem_biUnion.2 ⟨t, List.mem_toFinset.2 ht, htS⟩⟩))
  have hnc : (bottomMonomials fun j => dnfToSigmaPiSigmaPi (D j)).ncard ≤ #suppSet := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub suppSet.finite_toSet
  have hcard : #suppSet ≤ 1 + ∑ j : Fin L, (D j).symbolSize * 2 ^ s := by
    refine (card_insert_le _ _).trans ?_
    rw [add_comm]
    refine Nat.add_le_add_left (card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)) 1
    refine card_biUnion_le.trans ?_
    calc ∑ t ∈ (D j).toFinset, #((monomialBasis (ZMod 2) V).repr (termPoly t)).support
        ≤ ∑ _t ∈ (D j).toFinset, 2 ^ s := Finset.sum_le_sum fun t ht =>
          (card_support_repr_termPoly_le t).trans
            (Nat.pow_le_pow_right (by norm_num) (hwidth j t (List.mem_toFinset.1 ht)))
      _ = #(D j).toFinset * 2 ^ s := by simp
      _ ≤ (D j).symbolSize * 2 ^ s := Nat.mul_le_mul_right _
          (List.toFinset_card_le (D j) |>.trans (D j).length_le_symbolSize)
  rw [Finset.sum_mul]
  exact hnc.trans hcard

/-- **Proposition 7.15** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (general width `s`):
every semantic `Res(s)` refutation `D` of a CNF `φ` translates to a semantic `ΣΠΣΠ`-PC refutation
`π` of `φ.toBoolPolys (ZMod 2)` with at most `S` top product terms and at most `1 + S * 2 ^ s`
distinct bottom monomials, where `S = ∑ j, (D j).symbolSize`. -/
theorem IsSemanticResSRefutation.exists_sigmaPiSigmaPi {V : Type*} [Fintype V]
    {s L : ℕ} {φ : CNF V} {D : Fin L → DNF V} (hD : IsSemanticResSRefutation s φ D) :
    ∃ π : Fin L → SigmaPiSigmaPi V,
      IsSemanticRefutation
        ((fun g => {x | g x = 0}) ''
          (evalCubeHom V (ZMod 2) '' {p | p ∈ φ.toBoolPolys (ZMod 2)}))
        (fun j => {x | (π j).eval x = 0}) ∧
      (topProductTerms π).ncard ≤ ∑ j : Fin L, (D j).symbolSize ∧
      (bottomMonomials π).ncard ≤ 1 + (∑ j : Fin L, (D j).symbolSize) * 2 ^ s := by
  refine ⟨fun j => dnfToSigmaPiSigmaPi (D j), ?_, ?_, ?_⟩
  · have hinit : ((fun c : Clause V => {σ | c.eval σ = true}) '' {c | c ∈ φ}) =
        ((fun g => {x | g x = 0}) ''
          (evalCubeHom V (ZMod 2) '' {p | p ∈ φ.toBoolPolys (ZMod 2)})) := by
      ext S
      simp only [Set.mem_image, Set.mem_ofPred_eq, CNF.toBoolPolys, List.mem_map]
      constructor
      · rintro ⟨c, hc, rfl⟩
        refine ⟨evalCubeHom V (ZMod 2) (Clause.toBoolPoly (ZMod 2) c),
          ⟨Clause.toBoolPoly (ZMod 2) c, ⟨c, hc, rfl⟩, rfl⟩, ?_⟩
        ext σ
        simp [evalCubeHom_apply, Clause.eval_toBoolPoly]
      · rintro ⟨g, ⟨p, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
        refine ⟨c, hc, ?_⟩
        ext σ
        simp [evalCubeHom_apply, Clause.eval_toBoolPoly]
    have hlines : (fun j => {σ | (D j).eval σ = true}) =
        fun j => {x | (dnfToSigmaPiSigmaPi (D j)).eval x = 0} := by
      funext j
      ext σ
      exact (eval_dnfToSigmaPiSigmaPi_eq_zero_iff (D j) σ).symm
    rw [← hinit, ← hlines]
    exact hD.2
  · let f : Fin L → ((V → Bool) → ZMod 2) := fun j => (dnfToSigmaPiSigmaPi (D j)).eval
    have hsub : topProductTerms (fun j => dnfToSigmaPiSigmaPi (D j)) ⊆ Set.range f := by
      rintro g ⟨-, j, T, hT, rfl⟩
      simp only [dnfToSigmaPiSigmaPi, List.mem_singleton] at hT
      subst hT
      exact ⟨j, by simp [f, dnfToSigmaPiSigmaPi]⟩
    have hL : (topProductTerms fun j => dnfToSigmaPiSigmaPi (D j)).ncard ≤ L := by
      calc (topProductTerms fun j => dnfToSigmaPiSigmaPi (D j)).ncard
          ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub (Set.finite_range f)
        _ ≤ (Set.univ : Set (Fin L)).ncard := by
            rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
        _ = L := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hLS : L ≤ ∑ j : Fin L, (D j).symbolSize := by
      calc L = ∑ _j : Fin L, 1 := by simp
        _ ≤ ∑ j : Fin L, (D j).symbolSize :=
          Finset.sum_le_sum fun j _ => (D j).one_le_symbolSize
    exact hL.trans hLS
  · exact ncard_bottomMonomials_dnfToSigmaPiSigmaPi_le hD.1

/-- **Proposition 7.15** for `Res(log)` (`s = Nat.clog 2 S`): a semantic `Res(log)` refutation of
symbol size `S` translates to a semantic `ΣΠΣΠ`-PC refutation with
`max (topProductTerms π).ncard (bottomMonomials π).ncard ≤ 3 * S ^ 2`. -/
theorem IsSemanticResSRefutation.exists_sigmaPiSigmaPi_of_resLog {V : Type*} [Fintype V]
    {L : ℕ} {φ : CNF V} {D : Fin L → DNF V}
    (hD : IsSemanticResSRefutation (Nat.clog 2 (∑ j : Fin L, (D j).symbolSize)) φ D) :
    ∃ π : Fin L → SigmaPiSigmaPi V,
      IsSemanticRefutation
        ((fun g => {x | g x = 0}) ''
          (evalCubeHom V (ZMod 2) '' {p | p ∈ φ.toBoolPolys (ZMod 2)}))
        (fun j => {x | (π j).eval x = 0}) ∧
      max (topProductTerms π).ncard (bottomMonomials π).ncard ≤
        3 * (∑ j : Fin L, (D j).symbolSize) ^ 2 := by
  set S := ∑ j : Fin L, (D j).symbolSize
  obtain ⟨π, hπ, htop, hbot⟩ := hD.exists_sigmaPiSigmaPi
  change (topProductTerms π).ncard ≤ S at htop
  change (bottomMonomials π).ncard ≤ 1 + S * 2 ^ Nat.clog 2 S at hbot
  have hS1 : 1 ≤ S := by
    obtain ⟨j₀, -⟩ := hD.2.2
    have hL : 1 ≤ L := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) j₀.isLt)
    calc 1 ≤ L := hL
      _ = ∑ _j : Fin L, 1 := by simp
      _ ≤ S := Finset.sum_le_sum fun j _ => (D j).one_le_symbolSize
  have hpow : 2 ^ Nat.clog 2 S ≤ 2 * S := by
    rcases eq_or_lt_of_le hS1 with h1 | hgt
    · rw [← h1]
      norm_num
    · have hclog : 1 ≤ Nat.clog 2 S := Nat.clog_pos (by norm_num) hgt
      have hlt : 2 ^ (Nat.clog 2 S - 1) < S := by
        by_contra! hle
        have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 hle
        omega
      have heq : 2 ^ Nat.clog 2 S = 2 * 2 ^ (Nat.clog 2 S - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hclog, pow_succ']
      omega
  refine ⟨π, hπ, max_le ?_ ?_⟩
  · nlinarith [htop, hS1]
  · nlinarith [hbot, hpow, hS1]

/-! ### Bridge from syntactic `ResSIsProof` to `IsSemanticResSRefutation` -/

private theorem eval_andIntro {V : Type*} {σ : V → Bool} {D₁ D₂ : DNF V} {t₁ t₂ : Term V}
    (h₁ : DNF.eval σ (t₁ :: D₁) = true) (h₂ : DNF.eval σ (t₂ :: D₂) = true) :
    DNF.eval σ ((t₁ ++ t₂) :: (D₁ ++ D₂)) = true := by
  obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff σ _).mp h₁
  refine (DNF.eval_eq_true_iff σ _).mpr ?_
  rcases List.mem_cons.mp ht with rfl | ht
  · obtain ⟨u, hu, hue⟩ := (DNF.eval_eq_true_iff σ _).mp h₂
    rcases List.mem_cons.mp hu with rfl | hu
    · refine ⟨t ++ u, List.mem_cons_self, (Term.eval_eq_true_iff σ _).mpr fun l hl => ?_⟩
      exact (List.mem_append.mp hl).elim
        ((Term.eval_eq_true_iff σ t).mp hte l) ((Term.eval_eq_true_iff σ u).mp hue l)
    · exact ⟨u, List.mem_cons_of_mem _ (List.mem_append_right _ hu), hue⟩
  · exact ⟨t, List.mem_cons_of_mem _ (List.mem_append_left _ ht), hte⟩

private theorem isSemanticDerivation_cons_reverse {V : Type*} {init : Set (Set (V → Bool))}
    {ls : List (DNF V)} {D : DNF V}
    (hls : IsSemanticDerivation init fun j : Fin ls.reverse.length =>
      {σ | (ls.reverse[j]).eval σ = true})
    (hstep : {σ | D.eval σ = true} ∈ init ∨
      ∃ i₁ i₂ : Fin ls.reverse.length,
        {σ | (ls.reverse[i₁]).eval σ = true} ∩ {σ | (ls.reverse[i₂]).eval σ = true} ⊆
          {σ | D.eval σ = true}) :
    IsSemanticDerivation init fun j : Fin (D :: ls).reverse.length =>
      {σ | ((D :: ls).reverse[j]).eval σ = true} := by
  have hlen : (D :: ls).reverse.length = ls.reverse.length + 1 := by simp
  let lift (i : Fin ls.reverse.length) : Fin (D :: ls).reverse.length :=
    ⟨i.val, hlen ▸ Nat.lt_succ_of_lt i.isLt⟩
  have hget_lt (i : Fin ls.reverse.length) : (D :: ls).reverse[lift i] = ls.reverse[i] := by
    simp only [List.reverse_cons, lift]
    exact List.getElem_append_left i.isLt
  intro j
  dsimp only
  by_cases hj : j.val < ls.reverse.length
  · let j' : Fin ls.reverse.length := ⟨j.val, hj⟩
    have hj_eq : (D :: ls).reverse[j] = ls.reverse[j'] := by
      have := hget_lt j'
      simpa [lift, j'] using this
    rw [hj_eq]
    rcases hls j' with h | h | ⟨i₁, i₂, h₁, h₂, hsub⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨lift i₁, lift i₂, h₁, h₂, ?_⟩)
      rw [hget_lt i₁, hget_lt i₂]
      exact hsub
  · have hjeq : j.val = ls.reverse.length := by omega
    have hj_eq : (D :: ls).reverse[j] = D := by
      simp [List.reverse_cons, hjeq]
    rw [hj_eq]
    rcases hstep with h | ⟨i₁, i₂, hsub⟩
    · exact Or.inl h
    · refine Or.inr (Or.inr ⟨lift i₁, lift i₂,
        by change i₁.val < j.val; omega, by change i₂.val < j.val; omega, ?_⟩)
      rw [hget_lt i₁, hget_lt i₂]
      exact hsub

private theorem exists_fin_getElem_of_mem_reverse {α : Type*} {ls : List α} {a : α} (ha : a ∈ ls) :
    ∃ i : Fin ls.reverse.length, ls.reverse[i] = a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 ha)
  exact ⟨⟨i, hi⟩, rfl⟩

/-- Reversing a syntactic `ResSIsProof` yields a semantic derivation from the clauses of `φ`. -/
private theorem isSemanticDerivation_of_resSIsProof {V : Type*} {s : ℕ} {φ : CNF V}
    {ls : List (DNF V)} (h : ResSIsProof s φ ls) :
    IsSemanticDerivation ((fun c : Clause V => {σ | c.eval σ = true}) '' {c | c ∈ φ})
      fun j : Fin ls.reverse.length => {σ | (ls.reverse[j]).eval σ = true} := by
  induction h with
  | nil => intro j; exact j.elim0
  | mem _ hc _ ih =>
    refine isSemanticDerivation_cons_reverse ih (Or.inl ?_)
    refine ⟨_, hc, ?_⟩
    ext σ
    simp only [Set.mem_ofPred_eq, DNF.eval_eq_true_iff, Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l, hl, hσ⟩
      exact ⟨[l], List.mem_map.2 ⟨l, hl, rfl⟩, by simp [hσ]⟩
    · rintro ⟨_, ht, hσ⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
      exact ⟨l, hl, by simpa using hσ⟩
  | andIntro _ h₁ h₂ _ ih =>
    obtain ⟨i₁, hi₁⟩ := exists_fin_getElem_of_mem_reverse h₁
    obtain ⟨i₂, hi₂⟩ := exists_fin_getElem_of_mem_reverse h₂
    exact isSemanticDerivation_cons_reverse ih <|
      Or.inr ⟨i₁, i₂, fun σ ⟨hs₁, hs₂⟩ => eval_andIntro (hi₁ ▸ hs₁) (hi₂ ▸ hs₂)⟩
  | cut _ h₁ h₂ _ ih =>
    obtain ⟨i₁, hi₁⟩ := exists_fin_getElem_of_mem_reverse h₁
    obtain ⟨i₂, hi₂⟩ := exists_fin_getElem_of_mem_reverse h₂
    refine isSemanticDerivation_cons_reverse ih (Or.inr ⟨i₁, i₂, fun σ ⟨hs₁, hs₂⟩ => ?_⟩)
    change DNF.eval σ _ = true
    have h₁' : DNF.eval σ _ = true := hi₁ ▸ hs₁
    have h₂' : DNF.eval σ _ = true := hi₂ ▸ hs₂
    rw [DNF.eval_append, Bool.or_eq_true] at h₁' ⊢
    rw [DNF.eval_cons, Bool.or_eq_true] at h₂'
    rcases h₁' with hJ | hD₁
    · rcases h₂' with hneg | hD₂
      · exfalso
        obtain ⟨_, ht, hte⟩ := (DNF.eval_eq_true_iff σ _).1 hJ
        obtain ⟨l, hlJ, rfl⟩ := List.mem_map.1 ht
        have hl1 : σ l.fst = l.snd := (Term.eval_eq_true_iff σ [l]).1 hte l List.mem_cons_self
        have hl2 := (Term.eval_eq_true_iff σ _).1 hneg _ (List.mem_map_of_mem hlJ)
        simp [Std.Sat.Literal.negate, hl1] at hl2
      · exact Or.inr hD₂
    · exact Or.inl hD₁
  | weakenAdd _ hD _ ih =>
    obtain ⟨i₁, hi₁⟩ := exists_fin_getElem_of_mem_reverse hD
    refine isSemanticDerivation_cons_reverse ih (Or.inr ⟨i₁, i₁, fun σ ⟨hs₁, _⟩ => ?_⟩)
    simp only [Set.mem_ofPred_eq, DNF.eval_cons]
    have hs' : DNF.eval σ _ = true := hi₁ ▸ hs₁
    rw [hs', Bool.or_true]
  | weakenDrop _ hD hsub _ ih =>
    obtain ⟨i₁, hi₁⟩ := exists_fin_getElem_of_mem_reverse hD
    refine isSemanticDerivation_cons_reverse ih (Or.inr ⟨i₁, i₁, fun σ ⟨hs₁, _⟩ => ?_⟩)
    obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff σ _).mp (hi₁ ▸ hs₁)
    refine (DNF.eval_eq_true_iff σ _).mpr ?_
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨_, List.mem_cons_self, (Term.eval_eq_true_iff σ _).mpr fun l hl =>
        (Term.eval_eq_true_iff σ _).mp hte l (hsub l hl)⟩
    · exact ⟨t, List.mem_cons_of_mem _ ht, hte⟩
  | weakenEquiv _ h₁ heqv ih =>
    obtain ⟨i₁, hi₁⟩ := exists_fin_getElem_of_mem_reverse h₁
    refine isSemanticDerivation_cons_reverse ih (Or.inr ⟨i₁, i₁, fun σ ⟨hs₁, _⟩ => ?_⟩)
    obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff σ _).mp (hi₁ ▸ hs₁)
    exact (DNF.eval_eq_true_iff σ _).mpr ⟨t, (heqv t).mp ht, hte⟩

/-- A syntactic `ResSIsProof` refutation (`[] ∈ ls`) yields a semantic `Res(s)` refutation with the
exact same total symbol size `(ls.map DNF.symbolSize).sum`. -/
theorem toSemanticResSRefutation_of_resSIsProof {V : Type*} {s : ℕ} {φ : CNF V} {ls : List (DNF V)}
    (h : ResSIsProof s φ ls) (hbot : ([] : DNF V) ∈ ls) :
    IsSemanticResSRefutation s φ (fun j : Fin ls.reverse.length => ls.reverse[j]) ∧
      (∑ j : Fin ls.reverse.length, (ls.reverse[j]).symbolSize) =
        (ls.map DNF.symbolSize).sum := by
  refine ⟨⟨fun j t ht => h.term_length_le (List.mem_reverse.1 (List.getElem_mem j.isLt)) ht,
    isSemanticDerivation_of_resSIsProof h, ?_⟩, ?_⟩
  · obtain ⟨j, hj⟩ := exists_fin_getElem_of_mem_reverse hbot
    exact ⟨j, by ext σ; simp [hj]⟩
  · calc ∑ j : Fin ls.reverse.length, (ls.reverse[j]).symbolSize
        = (ls.reverse.map DNF.symbolSize).sum := by
          rw [← List.sum_ofFn]
          congr 1
          exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp
      _ = (ls.map DNF.symbolSize).sum := by
          rw [List.map_reverse, List.sum_reverse]

/-! ### Corollary 7.16: quasi-polynomial lower bound for `Res(log)` on `PHP^{2n}_n` -/

/-- **Corollary 7.16** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (semantic `Res(log)`):
for every fixed `0 < δ < 1 / 2` (strictly covering `0 < δ < 1 / 4`) and all sufficiently large `n`,
every semantic `Res(log)` refutation of `PHP^{2n}_n` has symbol size at least
`exp (δ (ln n) ^ 2 / ln ln n)`. -/
theorem eventually_exp_le_resLog_pigeonhole {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (L : ℕ) (D : Fin L → DNF (Fin (2 * n) × Fin n)),
        IsSemanticResSRefutation (Nat.clog 2 (∑ j : Fin L, (D j).symbolSize))
          (CNF.pigeonhole (2 * n) n) D →
        Real.exp (δ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) ≤
          ((∑ j : Fin L, (D j).symbolSize : ℕ) : ℝ) := by
  set γ : ℝ := (2 * δ + 1) / 2 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hγ1 : γ < 1 := by rw [hγ]; linarith
  have hgap : 0 < γ - 2 * δ := by rw [hγ]; linarith
  have hlog : Tendsto (fun n : ℕ => (γ - 2 * δ) * Real.log (n : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hgap
  have hll_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < Real.log (Real.log (n : ℝ)) :=
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)
  filter_upwards [eventually_exp_le_max_sigmaPiSigmaPi_pigeonhole hγ0 hγ1,
    hlog.eventually (eventually_ge_atTop (Real.log 3)), hll_pos, eventually_ge_atTop 2]
    with n hlb hlog3 hllp hn2
  intro L D hD
  obtain ⟨π, hπ, hsize⟩ := hD.exists_sigmaPiSigmaPi_of_resLog
  set S : ℕ := ∑ j : Fin L, (D j).symbolSize
  have hbound : Real.exp (γ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) ≤
      3 * (S : ℝ) ^ 2 :=
    (hlb L π hπ).trans (by exact_mod_cast hsize)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by cast_linarith [hn2])
  have hll : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  have hfrac : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ)) := by
    rw [le_div_iff₀ hllp]
    nlinarith [hll, hlog_pos]
  have h3le : Real.log 3 ≤ (γ - 2 * δ) *
      ((Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) :=
    hlog3.trans (mul_le_mul_of_nonneg_left hfrac hgap.le)
  have hsq : (Real.exp (δ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ)))) ^ 2 ≤
      (S : ℝ) ^ 2 := by
    have hmul : 3 * (Real.exp (δ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ)))) ^ 2 ≤
        Real.exp (γ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have heq : Real.log 3 + (2 : ℕ) *
            (δ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) =
          Real.log 3 + 2 * δ * ((Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) := by
        push_cast; ring
      rw [heq, mul_div_assoc]
      linarith
    linarith [hmul, hbound]
  have hpos : 0 ≤ Real.exp (δ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) :=
    (Real.exp_pos _).le
  nlinarith [hsq, hpos, Nat.cast_nonneg (α := ℝ) S]

/-- **Corollary 7.16** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (syntactic `Res(log)`
via `ResSIsProof`): for every fixed `0 < δ < 1 / 2` and all sufficiently large `n`, every
syntactic `ResSIsProof` refutation `ls` of `PHP^{2n}_n` with term width bounded by
`Nat.clog 2 (ls.map DNF.symbolSize).sum` has symbol size at least
`exp (δ (ln n) ^ 2 / ln ln n)`. -/
theorem eventually_exp_le_resSIsProof_pigeonhole {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      ∀ ls : List (DNF (Fin (2 * n) × Fin n)),
        ResSIsProof (Nat.clog 2 (ls.map DNF.symbolSize).sum) (CNF.pigeonhole (2 * n) n) ls →
        ([] : DNF (Fin (2 * n) × Fin n)) ∈ ls →
        Real.exp (δ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) ≤
          ((ls.map DNF.symbolSize).sum : ℝ) := by
  filter_upwards [eventually_exp_le_resLog_pigeonhole hδ0 hδ1] with n hsem
  intro ls hproof hbot
  obtain ⟨hres, hsum⟩ := toSemanticResSRefutation_of_resSIsProof hproof hbot
  rw [← hsum] at hres ⊢
  exact hsem ls.reverse.length (fun j => ls.reverse[j]) hres

/-! ### Non-vacuity witness -/

/-- End-to-end non-vacuity check: a concrete 5-line syntactic `Res(1)` refutation of `PHP^2_1`
(`CNF.pigeonhole 2 1`) converts via `toSemanticResSRefutation_of_resSIsProof` and translates via
Proposition 7.15 (`exists_sigmaPiSigmaPi_of_resLog`) into a semantic `ΣΠΣΠ`-PC refutation
satisfying the `3 S ^ 2` bound. -/
private example :
    let ls : List (DNF (Fin 2 × Fin 1)) :=
      [[], [[((1, 0), false)]], [[((0, 0), false)], [((1, 0), false)]],
        [[((1, 0), true)]], [[((0, 0), true)]]]
    ∃ π : Fin ls.reverse.length → SigmaPiSigmaPi (Fin 2 × Fin 1),
      IsSemanticRefutation
        ((fun g => {x | g x = 0}) ''
          (evalCubeHom (Fin 2 × Fin 1) (ZMod 2) ''
            {p | p ∈ (CNF.pigeonhole 2 1).toBoolPolys (ZMod 2)}))
        (fun j => {x | (π j).eval x = 0}) ∧
      max (topProductTerms π).ncard (bottomMonomials π).ncard ≤
        3 * (ls.map DNF.symbolSize).sum ^ 2 := by
  intro ls
  have hp0 : CNF.pigeonClause 1 (0 : Fin 2) ∈ CNF.pigeonhole 2 1 :=
    CNF.mem_pigeonhole.2 (.inl ⟨0, rfl⟩)
  have hp1 : CNF.pigeonClause 1 (1 : Fin 2) ∈ CNF.pigeonhole 2 1 :=
    CNF.mem_pigeonhole.2 (.inl ⟨1, rfl⟩)
  have hh01 : CNF.holeClause (0 : Fin 2) 1 0 ∈ CNF.pigeonhole 2 1 :=
    CNF.mem_pigeonhole.2 (.inr ⟨0, 1, 0, by decide, rfl⟩)
  have h1 : ResSIsProof 1 (CNF.pigeonhole 2 1) [[[((0, 0), true)]]] :=
    ResSIsProof.nil.mem hp0 le_rfl
  have h2 : ResSIsProof 1 (CNF.pigeonhole 2 1) [[[((1, 0), true)]], [[((0, 0), true)]]] :=
    h1.mem hp1 le_rfl
  have h3 : ResSIsProof 1 (CNF.pigeonhole 2 1)
      [[[((0, 0), false)], [((1, 0), false)]], [[((1, 0), true)]], [[((0, 0), true)]]] :=
    h2.mem hh01 le_rfl
  have h4 : ResSIsProof 1 (CNF.pigeonhole 2 1)
      [[[((1, 0), false)]], [[((0, 0), false)], [((1, 0), false)]],
        [[((1, 0), true)]], [[((0, 0), true)]]] :=
    h3.cut (J := [((0, 0), false)]) (D₁ := [[((1, 0), false)]]) (D₂ := [])
      (by simp) (by simp [Std.Sat.Literal.negate]) (by simp)
  have h5 : ResSIsProof 1 (CNF.pigeonhole 2 1) ls :=
    h4.cut (J := [((1, 0), false)]) (D₁ := []) (D₂ := [])
      (by simp) (by simp [Std.Sat.Literal.negate]) (by simp)
  have hproof : ResSIsProof (Nat.clog 2 (ls.map DNF.symbolSize).sum)
      (CNF.pigeonhole 2 1) ls := h5.mono_s (by decide)
  obtain ⟨hsem, hsum⟩ := toSemanticResSRefutation_of_resSIsProof hproof (by simp [ls])
  rw [← hsum] at hsem ⊢
  exact hsem.exists_sigmaPiSigmaPi_of_resLog

end Cslib.Logic.PL.SemanticPC
