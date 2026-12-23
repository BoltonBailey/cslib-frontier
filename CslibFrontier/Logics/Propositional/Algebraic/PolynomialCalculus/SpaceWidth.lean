/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Multigraph
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Space
public import CslibFrontier.Logics.Propositional.Pigeonhole.Extension
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.Tseitin
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.Semantics.LTS.RelSeries
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Resolution
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.Resolution.PigeonholeSpace
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial calculus space bounds resolution width

**PCR monomial space bounds resolution width quadratically** [Galesi, Kołodziejczyk and
Thapen][GalesiKolodziejczykThapen2025]: if a `k`-CNF formula `φ` has a twin-variable PCR refutation
in distinct-monomial space `s` over any nontrivial commutative ring `R`, then `φ` has a resolution
refutation of width at most `s ^ 2 + 2 * s + k - 2`
(`Cslib.Logic.PL.PC.RefutableInSpace.refutableInWidth`). Equivalently, if Duplicator has a winning
strategy in the Boolean existential `p`-pebble game on `φ` (`Cslib.Logic.PL.CNF.DuplicatorStrategy`)
[Atserias and Dalmau][AtseriasDalmau2008], then `p + 2 ≤ s ^ 2 + 2 * s + k`
(`Cslib.Logic.PL.CNF.DuplicatorStrategy.add_two_le_of_pcr_refutableInSpace`).

## Proof overview and constants

The proof follows the forcing argument of [Galesi, Kołodziejczyk and
Thapen][GalesiKolodziejczykThapen2025] over an Atserias–Dalmau family `S : DuplicatorStrategy φ p`.
A partial assignment `(σ, d) ∈ S` *sets a monomial `μ` to zero* if it falsifies some literal in
`μ.support`, and *forces `μ` to one* if no extension of `(σ, d)` in `S` sets `μ` to zero. When
`(σ, d)` decides every monomial appearing in a configuration `M`, its forced evaluation agrees with
the ring homomorphism `MvPolynomial.eval (forcedEval S σ d)`. Along a refutation `M₀, …, M_T` in
distinct-monomial space `s`, induction on `r = 0, …, s + 1` narrows to an interval `(i, j)` with
`(σ, d) ⊩ M_i`, `(σ, d) ⊩ ¬ M_j`, and `(σ, d)` guaranteeing `r` non-zero monomials in every
strictly intermediate configuration `M_l` (`i < l < j`). At level `r`, shrinking via one witness
variable per zeroed monomial grows `|d|` by at most `2 * (s - r)`, so at `r = s + 1` no
intermediate index can exist (`j = i + 1`) and `|d| ≤ s ^ 2 + 2 * s - 1`. Single-step soundness of
forcing then yields a contradiction whenever `|d| + max k 1 ≤ p`.

Accounting for `∑_{r=0}^{s} 2 * (s - r)` yields the explicit quadratic bound
`s ^ 2 + 2 * s + k - 2` over every nontrivial commutative ring `R` (not only fields), since
`forcedEval` is a `{0, 1}`-valued ring homomorphism.

## Consequences

* **PCR degree versus PCR space**: composing with `CNF.RefutableInWidth.pcr_refutableInDegree`
  shows that a PCR refutation in distinct-monomial space `s` implies a PCR refutation of degree at
  most `s ^ 2 + 2 * s + k - 1` (`Cslib.Logic.PL.PC.RefutableInSpace.pcr_refutableInDegree`).
* **Extended pigeonhole formulas**: every PCR refutation of `EPHP^m_n` over any nontrivial
  commutative ring requires distinct-monomial space `s` with `n ≤ (s + 1) ^ 2`
  (`Cslib.Logic.PL.CNF.le_sq_of_pcr_refutableInSpace_pigeonholeExt`).
* **Tseitin formulas on expanders**: on every connected multigraph of max incidence `k`,
  `minBalancedCut ends ≤ s ^ 2 + 2 * s + k - 2`
  (`Cslib.Logic.PL.Tseitin.minBalancedCut_le_of_pcr_refutableInSpace`), yielding unsatisfiable
  `120`-CNFs on `O(n)` variables needing PCR monomial space `Ω(√n)` (`n ≤ 108000 * s ^ 2`) over
  every nontrivial commutative ring (`Cslib.Logic.PL.CNF.exists_forall_pcr_refutableInSpace_le`).

## Main results

* `Cslib.Logic.PL.CNF.DuplicatorStrategy.add_two_le_of_pcr_refutableInSpace`: PCR monomial-space
  lower bound from a Duplicator strategy.
* `Cslib.Logic.PL.PC.RefutableInSpace.refutableInWidth`: **Galesi–Kołodziejczyk–Thapen
  space–width inequality**.
* `Cslib.Logic.PL.PC.RefutableInSpace.pcr_refutableInDegree`: PCR degree bounded quadratically by
  PCR monomial space.
* `Cslib.Logic.PL.CNF.le_sq_of_pcr_refutableInSpace_pigeonholeExt`: `Ω(√n)` PCR monomial-space
  lower bound for `EPHP^m_n`.
* `Cslib.Logic.PL.Tseitin.minBalancedCut_le_of_pcr_refutableInSpace`,
  `Cslib.Logic.PL.Tseitin.edgeExpansion_mul_card_div_three_add_two_le_of_pcr_refutableInSpace`,
  `Cslib.Logic.PL.CNF.exists_forall_pcr_refutableInSpace_le`: `Ω(√n)` PCR monomial-space lower
  bounds for Tseitin formulas over every nontrivial commutative ring.

## References

* [A. Atserias, V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [N. Galesi, L. A. Kołodziejczyk, N. Thapen, *Polynomial calculus space and resolution
  width*][GalesiKolodziejczykThapen2025]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Finset

section Forcing

variable {V R : Type*} [DecidableEq V] [CommRing R] {φ : CNF V}

/-! ### Partial-assignment extension and forcing -/

/-- `(τ, e)` extends the partial assignment `(σ, d)`. -/
private def Extends (σ : V → Bool) (d : Finset V) (τ : V → Bool) (e : Finset V) : Prop :=
  d ⊆ e ∧ ∀ x ∈ d, τ x = σ x

omit [DecidableEq V] in
private theorem Extends.refl (σ : V → Bool) (d : Finset V) : Extends σ d σ d :=
  ⟨Finset.Subset.refl d, fun _ _ => rfl⟩

omit [DecidableEq V] in
private theorem Extends.trans {σ₁ σ₂ σ₃ : V → Bool} {d₁ d₂ d₃ : Finset V}
    (h₁ : Extends σ₁ d₁ σ₂ d₂) (h₂ : Extends σ₂ d₂ σ₃ d₃) : Extends σ₁ d₁ σ₃ d₃ :=
  ⟨h₁.1.trans h₂.1, fun x hx => (h₂.2 x (h₁.1 hx)).trans (h₁.2 x hx)⟩

/-- `(σ, d)` sets a monomial `μ` to zero: some literal variable in `μ.support` is falsified by
`(σ, d)`. -/
private def SetsZero (σ : V → Bool) (d : Finset V) (μ : Literal V →₀ ℕ) : Prop :=
  ∃ l ∈ μ.support, l.1 ∈ d ∧ σ l.1 ≠ l.2

omit [DecidableEq V] in
private theorem SetsZero.mono {σ τ : V → Bool} {d e : Finset V} {μ : Literal V →₀ ℕ}
    (hext : Extends σ d τ e) (h : SetsZero σ d μ) : SetsZero τ e μ := by
  obtain ⟨l, hl, hld, hne⟩ := h
  exact ⟨l, hl, hext.1 hld, by rwa [hext.2 l.1 hld]⟩

/-- `(σ, d)` forces literal `l` to `1` in strategy `S`: no extension of `(σ, d)` in `S` falsifies
`l`. -/
private def ForcesLitOne {p : ℕ} (S : CNF.DuplicatorStrategy φ p) (σ : V → Bool) (d : Finset V)
    (l : Literal V) : Prop :=
  ∀ τ e, S.Mem τ e → Extends σ d τ e → ¬ (l.1 ∈ e ∧ τ l.1 ≠ l.2)

/-- `(σ, d)` forces monomial `μ` to `1` in strategy `S`: no extension of `(σ, d)` in `S` sets `μ`
to zero. -/
private def ForcesOne {p : ℕ} (S : CNF.DuplicatorStrategy φ p) (σ : V → Bool) (d : Finset V)
    (μ : Literal V →₀ ℕ) : Prop :=
  ∀ τ e, S.Mem τ e → Extends σ d τ e → ¬ SetsZero τ e μ

private theorem forcesOne_iff_forall_forcesLitOne {p : ℕ} (S : CNF.DuplicatorStrategy φ p)
    (σ : V → Bool) (d : Finset V) (μ : Literal V →₀ ℕ) :
    ForcesOne S σ d μ ↔ ∀ l ∈ μ.support, ForcesLitOne S σ d l :=
  ⟨fun h l hl τ e hτ hext hfal => h τ e hτ hext ⟨l, hl, hfal⟩,
    fun h τ e hτ hext ⟨l, hl, hfal⟩ => h l hl τ e hτ hext hfal⟩

private theorem ForcesOne.mono {p : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {σ τ : V → Bool} {d e : Finset V} {μ : Literal V →₀ ℕ}
    (hext : Extends σ d τ e) (h : ForcesOne S σ d μ) : ForcesOne S τ e μ :=
  fun ρ f hρ hext' => h ρ f hρ (hext.trans hext')

private theorem SetsZero.not_forcesOne {p : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {σ : V → Bool} {d : Finset V} {μ : Literal V →₀ ℕ}
    (hσ : S.Mem σ d) (h : SetsZero σ d μ) : ¬ ForcesOne S σ d μ :=
  fun hf => hf σ d hσ (Extends.refl σ d) h

/-- `(σ, d)` decides monomial `μ`: either it sets `μ` to `0` or it forces `μ` to `1`. -/
private def DecidesTerm {p : ℕ} (S : CNF.DuplicatorStrategy φ p) (σ : V → Bool) (d : Finset V)
    (μ : Literal V →₀ ℕ) : Prop :=
  SetsZero σ d μ ∨ ForcesOne S σ d μ

private theorem DecidesTerm.mono {p : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {σ τ : V → Bool} {d e : Finset V} {μ : Literal V →₀ ℕ}
    (hext : Extends σ d τ e) (h : DecidesTerm S σ d μ) : DecidesTerm S τ e μ :=
  h.elim (fun hz => Or.inl (hz.mono hext)) (fun ho => Or.inr (ho.mono hext))

/-- `(σ, d)` decides a configuration `M` if it decides every supported monomial in `M`. -/
private def DecidesConfig {p : ℕ} (S : CNF.DuplicatorStrategy φ p) (σ : V → Bool) (d : Finset V)
    (M : Finset (MvPolynomial (Literal V) R)) : Prop :=
  ∀ μ ∈ PC.monomials M, DecidesTerm S σ d μ

/-- The `{0, 1}`-valued assignment assigning `1` to literals forced to `1` by `(σ, d)` and `0`
otherwise. -/
private noncomputable def forcedEval {p : ℕ} (S : CNF.DuplicatorStrategy φ p)
    (σ : V → Bool) (d : Finset V) : Literal V → R :=
  open Classical in fun l => if ForcesLitOne S σ d l then 1 else 0

/-- On a decided monomial, `MvPolynomial.eval (forcedEval S σ d)` evaluates to the coefficient
when `μ` is forced to `1` and to `0` otherwise. -/
private theorem eval_monomial_forcedEval {p : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {σ : V → Bool} {d : Finset V} (hσ : S.Mem σ d) {μ : Literal V →₀ ℕ} (a : R)
    (hdec : DecidesTerm S σ d μ) :
    MvPolynomial.eval (forcedEval (R := R) S σ d) (MvPolynomial.monomial μ a) =
      open Classical in if ForcesOne S σ d μ then a else 0 := by
  classical
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  split_ifs with h1
  · rw [Finset.prod_eq_one fun l hl => by
      simp [forcedEval, (forcesOne_iff_forall_forcesLitOne S σ d μ).1 h1 l hl], mul_one]
  · obtain ⟨l, hl, hld, hne⟩ := hdec.resolve_right h1
    have hnot : ¬ ForcesLitOne S σ d l := fun hf => hf σ d hσ (Extends.refl σ d) ⟨hld, hne⟩
    rw [Finset.prod_eq_zero hl (by
      simp [forcedEval, hnot, zero_pow (Finsupp.mem_support_iff.1 hl)]), mul_zero]

/-- On a polynomial whose supported monomials are all decided by `(σ, d)`, extending to `(τ, e)`
in `S` leaves `MvPolynomial.eval (forcedEval S _ _)` unchanged. -/
private theorem eval_forcedEval_eq_of_extends {p : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {σ τ : V → Bool} {d e : Finset V} (hσ : S.Mem σ d) (hτ : S.Mem τ e)
    (hext : Extends σ d τ e) {q : MvPolynomial (Literal V) R}
    (hdec : ∀ μ ∈ q.support, DecidesTerm S σ d μ) :
    MvPolynomial.eval (forcedEval (R := R) S τ e) q =
      MvPolynomial.eval (forcedEval (R := R) S σ d) q := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  conv_rhs => rw [q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hdσ := hdec μ hμ
  rw [eval_monomial_forcedEval hτ _ (hdσ.mono hext), eval_monomial_forcedEval hσ _ hdσ]
  have hiff : ForcesOne S τ e μ ↔ ForcesOne S σ d μ :=
    ⟨fun hτ1 => hdσ.resolve_left fun hz => (hz.mono hext).not_forcesOne hτ hτ1, (·.mono hext)⟩
  simp [hiff]

private theorem eval_forcedEval_eq_of_decidesConfig {p : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {σ τ : V → Bool} {d e : Finset V} (hσ : S.Mem σ d) (hτ : S.Mem τ e)
    (hext : Extends σ d τ e) {M : Finset (MvPolynomial (Literal V) R)}
    (hdec : DecidesConfig S σ d M) {q : MvPolynomial (Literal V) R} (hq : q ∈ M) :
    MvPolynomial.eval (forcedEval (R := R) S τ e) q =
      MvPolynomial.eval (forcedEval (R := R) S σ d) q :=
  eval_forcedEval_eq_of_extends hσ hτ hext fun μ hμ => hdec μ (PC.mem_monomials.2 ⟨q, hq, hμ⟩)

/-- `(σ, d)` forces a configuration `M` (`(σ, d) ⊩ M`): it decides `M` and evaluates every
polynomial in `M` to `0`. -/
private def ForcesConfig {p : ℕ} (S : CNF.DuplicatorStrategy φ p) (σ : V → Bool) (d : Finset V)
    (M : Finset (MvPolynomial (Literal V) R)) : Prop :=
  DecidesConfig S σ d M ∧ ∀ q ∈ M, MvPolynomial.eval (forcedEval (R := R) S σ d) q = 0

/-- `(σ, d)` forces the negation of a configuration `M` (`(σ, d) ⊩ ¬ M`): it decides `M` and
evaluates some polynomial in `M` to a nonzero value. -/
private def ForcesNotConfig {p : ℕ} (S : CNF.DuplicatorStrategy φ p) (σ : V → Bool) (d : Finset V)
    (M : Finset (MvPolynomial (Literal V) R)) : Prop :=
  DecidesConfig S σ d M ∧ ∃ q ∈ M, MvPolynomial.eval (forcedEval (R := R) S σ d) q ≠ 0

private theorem ForcesConfig.mono {p : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {σ τ : V → Bool} {d e : Finset V} {M : Finset (MvPolynomial (Literal V) R)}
    (hσ : S.Mem σ d) (hτ : S.Mem τ e) (hext : Extends σ d τ e)
    (h : ForcesConfig S σ d M) : ForcesConfig S τ e M :=
  ⟨fun μ hμ => (h.1 μ hμ).mono hext,
    fun q hq => (eval_forcedEval_eq_of_decidesConfig hσ hτ hext h.1 hq).trans (h.2 q hq)⟩

private theorem ForcesNotConfig.mono {p : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {σ τ : V → Bool} {d e : Finset V} {M : Finset (MvPolynomial (Literal V) R)}
    (hσ : S.Mem σ d) (hτ : S.Mem τ e) (hext : Extends σ d τ e)
    (h : ForcesNotConfig S σ d M) : ForcesNotConfig S τ e M :=
  ⟨fun μ hμ => (h.1 μ hμ).mono hext,
    h.2.imp fun q ⟨hq, hne⟩ => ⟨hq, by rwa [eval_forcedEval_eq_of_decidesConfig hσ hτ hext h.1 hq]⟩⟩

private theorem forcesConfig_or_forcesNotConfig {p : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {σ : V → Bool} {d : Finset V} {M : Finset (MvPolynomial (Literal V) R)}
    (hdec : DecidesConfig S σ d M) :
    ForcesConfig S σ d M ∨ ForcesNotConfig S σ d M := by
  by_cases h : ∀ q ∈ M, MvPolynomial.eval (forcedEval (R := R) S σ d) q = 0
  · exact Or.inl ⟨hdec, h⟩
  · push Not at h
    exact Or.inr ⟨hdec, h⟩

/-! ### Guaranteed non-zeroes and shrinking -/

/-- The monomials in configuration `M` that are not set to `0` by `(σ, d)`. -/
private noncomputable def nz (M : Finset (MvPolynomial (Literal V) R))
    (σ : V → Bool) (d : Finset V) : Finset (Literal V →₀ ℕ) :=
  open Classical in (PC.monomials M).filter fun μ => ¬ SetsZero σ d μ

omit [DecidableEq V] in
private theorem nz_subset_of_extends {M : Finset (MvPolynomial (Literal V) R)}
    {σ τ : V → Bool} {d e : Finset V} (hext : Extends σ d τ e) :
    nz M τ e ⊆ nz M σ d := by
  classical
  intro μ hμ
  simp only [nz, Finset.mem_filter] at hμ ⊢
  exact ⟨hμ.1, fun hz => hμ.2 (hz.mono hext)⟩

omit [DecidableEq V] in
private theorem card_nz_le_monomialSpace (M : Finset (MvPolynomial (Literal V) R))
    (σ : V → Bool) (d : Finset V) : (nz M σ d).card ≤ PC.monomialSpace M := by
  classical
  rw [PC.monomialSpace_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- `(σ, d)` guarantees `m` non-zeroes in `M` [Galesi, Kołodziejczyk and
Thapen][GalesiKolodziejczykThapen2025]: every extension `(τ, e) ∈ S` leaves at least `m` monomials
of `M` not set to `0`. -/
private def Guarantees {p : ℕ} (S : CNF.DuplicatorStrategy φ p)
    (M : Finset (MvPolynomial (Literal V) R)) (σ : V → Bool) (d : Finset V) (m : ℕ) : Prop :=
  ∀ τ e, S.Mem τ e → Extends σ d τ e → m ≤ (nz M τ e).card

private theorem Guarantees.mono {p : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {M : Finset (MvPolynomial (Literal V) R)} {σ τ : V → Bool} {d e : Finset V} {m : ℕ}
    (hext : Extends σ d τ e) (h : Guarantees S M σ d m) : Guarantees S M τ e m :=
  fun ρ f hρ hext' => h ρ f hρ (hext.trans hext')

/-- If `(σ, d)` guarantees `m` non-zeroes in `M` and achieves exactly `m` non-zeroes, then `(σ, d)`
decides `M` [Galesi, Kołodziejczyk and Thapen][GalesiKolodziejczykThapen2025]. -/
private theorem decidesConfig_of_guarantees {p : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {M : Finset (MvPolynomial (Literal V) R)} {σ : V → Bool} {d : Finset V} {m : ℕ}
    (hguar : Guarantees S M σ d m) (hcard : (nz M σ d).card = m) :
    DecidesConfig S σ d M := by
  classical
  intro μ hμ
  by_cases hz : SetsZero σ d μ
  · exact Or.inl hz
  · refine Or.inr fun τ e hτ hext hz' => ?_
    have hsub : nz M τ e ⊆ nz M σ d := nz_subset_of_extends hext
    have hmem : μ ∈ nz M σ d := Finset.mem_filter.2 ⟨hμ, hz⟩
    have hnmem : μ ∉ nz M τ e := fun h => (Finset.mem_filter.1 h).2 hz'
    have hlt : (nz M τ e).card < (nz M σ d).card :=
      Finset.card_lt_card ⟨hsub, fun hle => hnmem (hle hmem)⟩
    have hge := hguar τ e hτ hext
    omega

/-- Shrinking lemma [Galesi, Kołodziejczyk and Thapen][GalesiKolodziejczykThapen2025]: if `(τ, e)`
extends `(σ, d)` in `S` and leaves `m` non-zeroes in a space-`s` configuration `M`, then restricting
`(τ, e)` to `d` plus at most `s - m` witness variables preserves the exact non-zero set `nz M`. -/
private theorem exists_shrink_nz {p s m : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {M : Finset (MvPolynomial (Literal V) R)} (hMs : PC.monomialSpace M ≤ s)
    {σ τ : V → Bool} {d e : Finset V} (hτ : S.Mem τ e) (hext : Extends σ d τ e)
    (hcard : (nz M τ e).card = m) :
    ∃ e' : Finset V, S.Mem τ e' ∧ Extends σ d τ e' ∧ Extends τ e' τ e ∧
      e'.card ≤ d.card + (s - m) ∧ (nz M τ e').card = m := by
  classical
  let Z := (PC.monomials M).filter fun μ => SetsZero τ e μ
  have hZcard : Z.card ≤ s - m := by
    rw [Finset.card_filter_eq_sub, ← PC.monomialSpace_eq_card]
    have hnz : ((PC.monomials M).filter fun μ => ¬ SetsZero τ e μ).card = m := hcard
    omega
  choose l hl hle hne using fun μ : {μ // μ ∈ Z} => (Finset.mem_filter.1 μ.property).2
  let vars : Finset V := Z.attach.image fun μ => (l μ).1
  have hvars_sub : vars ⊆ e := Finset.image_subset_iff.2 fun μ _ => hle μ
  have hvars_card : vars.card ≤ s - m :=
    (Finset.card_image_le.trans_eq Finset.card_attach).trans hZcard
  let e' : Finset V := d ∪ vars
  have he'_sub : e' ⊆ e := Finset.union_subset hext.1 hvars_sub
  have hnz_eq : nz M τ e' = nz M τ e := by
    ext μ
    simp only [nz, Finset.mem_filter, and_congr_right_iff]
    intro hμ
    constructor
    · intro hnot hz
      have hμZ : μ ∈ Z := Finset.mem_filter.2 ⟨hμ, hz⟩
      let μ' : {μ // μ ∈ Z} := ⟨μ, hμZ⟩
      exact hnot ⟨l μ', hl μ',
        Finset.mem_union_right d (Finset.mem_image_of_mem _ (Finset.mem_attach _ μ')), hne μ'⟩
    · intro hnot hz
      exact hnot (hz.mono ⟨he'_sub, fun _ _ => rfl⟩)
  refine ⟨e', S.restrict hτ he'_sub, ⟨Finset.subset_union_left, hext.2⟩,
    ⟨he'_sub, fun _ _ => rfl⟩, ?_, by rw [hnz_eq, hcard]⟩
  exact (Finset.card_union_le d vars).trans (Nat.add_le_add_left hvars_card d.card)

/-- Shrinking a guaranteeing extension produces a small domain deciding `M` with the same forced
evaluations on `M`. -/
private theorem exists_shrink_decides {p s m : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {M : Finset (MvPolynomial (Literal V) R)} (hMs : PC.monomialSpace M ≤ s)
    {σ τ : V → Bool} {d e : Finset V} (hτ : S.Mem τ e) (hext : Extends σ d τ e)
    (hguar : Guarantees S M σ d m) (hcard : (nz M τ e).card = m) :
    ∃ e' : Finset V, S.Mem τ e' ∧ Extends σ d τ e' ∧ e'.card ≤ d.card + (s - m) ∧
      DecidesConfig S τ e' M ∧
      ∀ q ∈ M, MvPolynomial.eval (forcedEval (R := R) S τ e') q =
        MvPolynomial.eval (forcedEval (R := R) S τ e) q := by
  obtain ⟨e', he', hext₁, hext₂, hcard', hnz'⟩ := exists_shrink_nz hMs hτ hext hcard
  have hdec := decidesConfig_of_guarantees (hguar.mono hext₁) hnz'
  exact ⟨e', he', hext₁, hcard', hdec,
    fun q hq => (eval_forcedEval_eq_of_decidesConfig he' hτ hext₂ hdec hq).symm⟩

/-! ### Single-step soundness of forcing -/

/-- Under `|d| + max k 1 ≤ p`, every clause axiom `c.toPCRPoly R` for `c ∈ φ` evaluates to `0`
under `forcedEval S σ d`. -/
private theorem eval_forcedEval_toPCRPoly_eq_zero {k p : ℕ} {S : CNF.DuplicatorStrategy φ p}
    (hk : ∀ c ∈ φ, c.width ≤ k) {σ : V → Bool} {d : Finset V} (hσ : S.Mem σ d)
    (hd : d.card + max k 1 ≤ p) {c : Clause V} (hc : c ∈ φ) :
    MvPolynomial.eval (forcedEval (R := R) S σ d) (c.toPCRPoly R) = 0 := by
  have hcard : (c.toFinset.image Prod.fst).card ≤ k := Finset.card_image_le.trans (hk c hc)
  obtain ⟨τ, hτ, hag⟩ := S.exists_extend_union hσ (c.toFinset.image Prod.fst) (by omega)
  have hsat : ∃ l ∈ c, l.1 ∈ d ∪ c.toFinset.image Prod.fst ∧ τ l.1 = l.2 := by
    by_contra hns
    refine S.not_falsifies hτ c hc fun l hl => ?_
    have hld := Finset.mem_union_right d
      (Finset.mem_image_of_mem Prod.fst (List.mem_toFinset.2 hl))
    exact ⟨hld, fun he => hns ⟨l, hl, hld, he⟩⟩
  obtain ⟨l, hl, hld, hτl⟩ := hsat
  have hnot : ¬ ForcesLitOne S σ d l.negate := fun hf =>
    hf τ (d ∪ c.toFinset.image Prod.fst) hτ ⟨Finset.subset_union_left, hag⟩
      ⟨hld, by simp [Std.Internal.Sat.Literal.negate, hτl]⟩
  rw [Clause.toPCRPoly_eq_prod, map_prod]
  exact Finset.prod_eq_zero (List.mem_toFinset.2 hl) (by simp [forcedEval, hnot])

/-- Under `d.card < p`, a complementarity axiom `PCR.complementAxiom v` whose literals are decided
by `(σ, d)` evaluates to `0` under `forcedEval S σ d`. -/
private theorem eval_forcedEval_complementAxiom_eq_zero [Nontrivial R] {p : ℕ}
    {S : CNF.DuplicatorStrategy φ p} {σ : V → Bool} {d : Finset V} (hσ : S.Mem σ d)
    (hdlt : d.card < p) {v : V}
    (hdec : ∀ μ ∈ (PCR.complementAxiom v : MvPolynomial (Literal V) R).support,
      DecidesTerm S σ d μ) :
    MvPolynomial.eval (forcedEval (R := R) S σ d)
      (PCR.complementAxiom v : MvPolynomial (Literal V) R) = 0 := by
  by_cases hv : v ∈ d
  · have hiff (b : Bool) : ForcesLitOne S σ d (v, b) ↔ σ v = b :=
      ⟨fun hf => by_contra fun hne => hf σ d hσ (Extends.refl σ d) ⟨hv, hne⟩,
       fun hσv τ e _ hext ⟨_, hne⟩ => hne ((hext.2 v hv).trans hσv)⟩
    simp only [PCR.complementAxiom, map_sub, map_add, map_one, eval_X, forcedEval, hiff]
    cases σ v <;> simp
  · have hforces (b : Bool) : ForcesLitOne S σ d (v, b) := by
      have hmem : Finsupp.single (v, b) 1 ∈
          (PCR.complementAxiom v : MvPolynomial (Literal V) R).support := by
        cases b <;> simp [MvPolynomial.mem_support_iff, PCR.complementAxiom,
          MvPolynomial.coeff_X, MvPolynomial.coeff_one, Finsupp.single_eq_single_iff]
      rcases hdec _ hmem with ⟨l, hl, hld, _⟩ | h1
      · have hlv : l = (v, b) := by simpa [Finsupp.support_single] using hl
        subst hlv
        exact (hv hld).elim
      · exact (forcesOne_iff_forall_forcesLitOne S σ d _).1 h1 (v, b) (by simp)
    obtain ⟨τ, hag, hτ⟩ := S.extend hσ hdlt v
    exact absurd ⟨Finset.mem_insert_self v d, by simp⟩
      (hforces (!τ v) τ (insert v d) hτ ⟨Finset.subset_insert v d, hag⟩)

/-- Under a strategy with `|d| + max k 1 ≤ p`, a single PCR step cannot transition from a forced
configuration `M` to a configuration `M'` whose negation is forced by the same `(σ, d)`. -/
private theorem not_forcesConfig_and_forcesNotConfig_step [Fintype V] [Nontrivial R]
    {k p : ℕ} {S : CNF.DuplicatorStrategy φ p} (hk : ∀ c ∈ φ, c.width ≤ k)
    {σ : V → Bool} {d : Finset V} (hσ : S.Mem σ d) (hd : d.card + max k 1 ≤ p)
    {M M' : Finset (MvPolynomial (Literal V) R)} {m : PC.ConfigMove (Literal V) R}
    (hstep : PC.ConfigStep (φ.toPCRPolys R) M m M')
    (hM : ForcesConfig S σ d M) (hM' : ForcesNotConfig S σ d M') : False := by
  classical
  obtain ⟨hdec', q, hqM', hqne⟩ := hM'
  refine hqne ?_
  cases hstep with
  | download hf hmem =>
    rcases (hmem q).1 hqM' with rfl | hqM
    · rcases List.mem_append.1 hf with hclause | hax
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hclause
        exact eval_forcedEval_toPCRPoly_eq_zero hk hσ hd hc
      · rcases List.mem_append.1 hax with hcomp | hbool
        · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hcomp
          exact eval_forcedEval_complementAxiom_eq_zero hσ (lt_of_lt_of_le (by omega) hd)
            fun μ hμ => hdec' μ (PC.mem_monomials.2 ⟨_, hqM', hμ⟩)
        · obtain ⟨l, rfl⟩ := Algebraic.mem_boolAxioms.1 hbool
          simp only [Algebraic.boolAxiom, map_sub, map_pow, eval_X, forcedEval]
          split_ifs <;> simp
    · exact hM.2 q hqM
  | linear a b hp₁ hq₁ hmem =>
    exact ((hmem q).1 hqM').elim (fun h => by simp [h, hM.2 _ hp₁, hM.2 _ hq₁]) (hM.2 q)
  | mulVar l hp₁ hmem =>
    exact ((hmem q).1 hqM').elim (fun h => by simp [h, hM.2 _ hp₁]) (hM.2 q)
  | erase _ hmem =>
    exact hM.2 q ((hmem q).1 hqM').2

/-! ### Level induction along a refutation path -/

/-- Arithmetic identity `∑ t ∈ range (s + 1), 2 * (s - t) = s * (s + 1)`. -/
private theorem sum_range_two_mul_sub (s : ℕ) :
    ∑ t ∈ Finset.range (s + 1), 2 * (s - t) = s * (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero]
    simp only [Nat.succ_sub_succ, ih]
    ring

/-- Base case (`r = 0`) of the forcing-interval induction along a refutation path `cs`. -/
private theorem forcing_level_zero [Nontrivial R] {p s T : ℕ}
    {S : CNF.DuplicatorStrategy φ p} {cs : Fin (T + 1) → Finset (MvPolynomial (Literal V) R)}
    (h0ltLast : (0 : Fin (T + 1)) < Fin.last T)
    (hcs0 : cs 0 = ∅) (h1Last : (1 : MvPolynomial (Literal V) R) ∈ cs (Fin.last T))
    (hspace : PC.monomialSpace (cs (Fin.last T)) ≤ s) :
    ∃ (i j : Fin (T + 1)) (σ : V → Bool) (d : Finset V),
      i < j ∧ S.Mem σ d ∧
      d.card ≤ s - 1 + ∑ t ∈ Finset.range 0, 2 * (s - t) ∧
      ForcesConfig (R := R) S σ d (cs i) ∧
      ForcesNotConfig (R := R) S σ d (cs j) ∧
      ∀ l : Fin (T + 1), i < l → l < j → Guarantees (R := R) S (cs l) σ d 0 := by
  classical
  obtain ⟨σ_init, d_init, h_init⟩ := S.nonempty
  have h_empty : S.Mem σ_init ∅ := S.restrict h_init (Finset.empty_subset _)
  have hne_nz : ∃ n : ℕ, ∃ τ e, S.Mem τ e ∧ (nz (cs (Fin.last T)) τ e).card = n :=
    ⟨_, σ_init, ∅, h_empty, rfl⟩
  set m₀ := Nat.find hne_nz
  obtain ⟨τ₀, e₀, hτ₀, hcard₀⟩ := Nat.find_spec hne_nz
  have hm₀_pos : 1 ≤ m₀ := (Finset.one_le_card.2 ⟨0, Finset.mem_filter.2
    ⟨PC.mem_monomials.2 ⟨1, h1Last, by simp⟩, by rintro ⟨l, hl, -⟩; simp at hl⟩⟩).trans_eq hcard₀
  obtain ⟨d₀, hd₀_mem, _, hd₀_card, hdec_last, _⟩ := exists_shrink_decides (σ := σ_init) hspace hτ₀
    ⟨Finset.empty_subset _, by simp⟩ (fun τ e hτ _ => Nat.find_min' hne_nz ⟨τ, e, hτ, rfl⟩) hcard₀
  simp only [Finset.card_empty, zero_add] at hd₀_card
  refine ⟨0, Fin.last T, τ₀, d₀, h0ltLast, hd₀_mem, by simp; omega,
    ⟨fun μ hμ => by simp [hcs0, PC.mem_monomials] at hμ, fun q hq => by simp [hcs0] at hq⟩,
    ⟨hdec_last, 1, h1Last, by simp⟩, fun _ _ _ _ _ _ _ => Nat.zero_le _⟩

/-- Left-endpoint advancement of the forcing-interval induction: move `i` to the largest index in
`(i, j)` reachable with `r` non-zeroes and forced positively, shrinking the witness domain by at
most `s - r`. -/
private theorem forcing_level_left_step {p s r T : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {cs : Fin (T + 1) → Finset (MvPolynomial (Literal V) R)}
    (hspace : ∀ l : Fin (T + 1), PC.monomialSpace (cs l) ≤ s)
    {i j : Fin (T + 1)} {σ : V → Bool} {d : Finset V}
    (hij : i < j) (hσ : S.Mem σ d)
    (hFi : ForcesConfig (R := R) S σ d (cs i)) (hFj : ForcesNotConfig (R := R) S σ d (cs j))
    (hguar : ∀ l : Fin (T + 1), i < l → l < j → Guarantees (R := R) S (cs l) σ d r) :
    ∃ (i' : Fin (T + 1)) (σ₁ : V → Bool) (d₁ : Finset V),
      i ≤ i' ∧ i' < j ∧ S.Mem σ₁ d₁ ∧ Extends σ d σ₁ d₁ ∧
      d₁.card ≤ d.card + (s - r) ∧
      ForcesConfig (R := R) S σ₁ d₁ (cs i') ∧
      ForcesNotConfig (R := R) S σ₁ d₁ (cs j) ∧
      ∀ l, i' < l → l < j → ∀ τ e, S.Mem τ e → Extends σ₁ d₁ τ e →
        (nz (cs l) τ e).card = r → ForcesNotConfig (R := R) S τ e (cs l) := by
  classical
  let G : Finset (Fin (T + 1)) := Finset.univ.filter fun l =>
    i < l ∧ l < j ∧ ∃ τ e, S.Mem τ e ∧ Extends σ d τ e ∧
      (nz (cs l) τ e).card = r ∧ ForcesConfig (R := R) S τ e (cs l)
  have hnotMem_G {l : Fin (T + 1)} (hil : i < l) (hlj : l < j) (hlG : l ∉ G)
      {τ : V → Bool} {e : Finset V} (hτ : S.Mem τ e) (hext : Extends σ d τ e)
      (hnz : (nz (cs l) τ e).card = r) : ForcesNotConfig (R := R) S τ e (cs l) :=
    (forcesConfig_or_forcesNotConfig
        (decidesConfig_of_guarantees ((hguar l hil hlj).mono hext) hnz)).resolve_left fun hFl =>
      hlG (Finset.mem_filter.2 ⟨Finset.mem_univ l, hil, hlj, τ, e, hτ, hext, hnz, hFl⟩)
  by_cases hG : G.Nonempty
  · let i' := G.max' hG
    obtain ⟨hi_lt, hi'_lt, τ₁, e₁, hτ₁, hext₁, hnz₁, hFi'⟩ :=
      (Finset.mem_filter.1 (Finset.max'_mem G hG)).2
    obtain ⟨d₁, hd₁_mem, hext_σd₁, hd₁_card, hdec_d₁, heval⟩ :=
      exists_shrink_decides (hspace i') hτ₁ hext₁ (hguar i' hi_lt hi'_lt) hnz₁
    refine ⟨i', τ₁, d₁, le_of_lt hi_lt, hi'_lt, hd₁_mem, hext_σd₁, hd₁_card,
      ⟨hdec_d₁, fun q hq => (heval q hq).trans (hFi'.2 q hq)⟩,
      hFj.mono hσ hd₁_mem hext_σd₁, fun l hi'l hlj τ e hτ hext_l hnz_l =>
        hnotMem_G (lt_trans hi_lt hi'l) hlj
          (fun hlG => not_lt_of_ge (Finset.le_max' G l hlG) hi'l) hτ (hext_σd₁.trans hext_l) hnz_l⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hG
    refine ⟨i, σ, d, le_rfl, hij, hσ, Extends.refl σ d, Nat.le_add_right _ _, hFi, hFj,
      fun l hil hlj τ e hτ hext_l hnz_l => hnotMem_G hil hlj (by simp [hG]) hτ hext_l hnz_l⟩

/-- Right-endpoint retraction of the forcing-interval induction: pull `j` down to the smallest index
in `(i', j)` failing to guarantee `r + 1` non-zeroes, growing the witness domain by at most
`s - r`. -/
private theorem forcing_level_right_step {p s r T : ℕ} {S : CNF.DuplicatorStrategy φ p}
    {cs : Fin (T + 1) → Finset (MvPolynomial (Literal V) R)}
    (hspace : ∀ l : Fin (T + 1), PC.monomialSpace (cs l) ≤ s)
    {i i' j : Fin (T + 1)} {σ σ₁ : V → Bool} {d d₁ : Finset V}
    (hii' : i ≤ i') (hi'j : i' < j) (hσ₁ : S.Mem σ₁ d₁) (hext₁ : Extends σ d σ₁ d₁)
    (hd₁_card : d₁.card ≤ s - 1 + (∑ t ∈ Finset.range r, 2 * (s - t)) + (s - r))
    (hFi' : ForcesConfig (R := R) S σ₁ d₁ (cs i'))
    (hFj₁ : ForcesNotConfig (R := R) S σ₁ d₁ (cs j))
    (hguar : ∀ l : Fin (T + 1), i < l → l < j → Guarantees (R := R) S (cs l) σ d r)
    (hbad_all : ∀ l, i' < l → l < j → ∀ τ e, S.Mem τ e → Extends σ₁ d₁ τ e →
      (nz (cs l) τ e).card = r → ForcesNotConfig (R := R) S τ e (cs l)) :
    ∃ (i'' j' : Fin (T + 1)) (σ₂ : V → Bool) (d₂ : Finset V),
      i'' < j' ∧ S.Mem σ₂ d₂ ∧
      d₂.card ≤ s - 1 + ∑ t ∈ Finset.range (r + 1), 2 * (s - t) ∧
      ForcesConfig (R := R) S σ₂ d₂ (cs i'') ∧
      ForcesNotConfig (R := R) S σ₂ d₂ (cs j') ∧
      ∀ l : Fin (T + 1), i'' < l → l < j' → Guarantees (R := R) S (cs l) σ₂ d₂ (r + 1) := by
  classical
  let B : Finset (Fin (T + 1)) := Finset.univ.filter fun l =>
    i' < l ∧ l < j ∧ ¬ Guarantees (R := R) S (cs l) σ₁ d₁ (r + 1)
  have hsum_step := Finset.sum_range_succ (fun t => 2 * (s - t)) r
  by_cases hB : B.Nonempty
  · set j' := B.min' hB
    have hj'mem : j' ∈ B := Finset.min'_mem B hB
    obtain ⟨hi'j', hj'j, hng⟩ := (Finset.mem_filter.1 hj'mem).2
    simp only [Guarantees, not_forall, not_le] at hng
    obtain ⟨τ₂, e₂, hτ₂, hext₂, hlt_r⟩ := hng
    have hgj' := (hguar j' (lt_of_le_of_lt hii' hi'j') hj'j).mono hext₁
    have hge_r := hgj' τ₂ e₂ hτ₂ hext₂
    have hcard_r : (nz (cs j') τ₂ e₂).card = r := by omega
    have hFj' := hbad_all j' hi'j' hj'j τ₂ e₂ hτ₂ hext₂ hcard_r
    obtain ⟨d₂, hd₂_mem, hext_σ₁d₂, hd₂_card, hdec_d₂, heval⟩ :=
      exists_shrink_decides (hspace j') hτ₂ hext₂ hgj' hcard_r
    refine ⟨i', j', τ₂, d₂, hi'j', hd₂_mem, by rw [hsum_step]; omega,
      hFi'.mono hσ₁ hd₂_mem hext_σ₁d₂,
      ⟨hdec_d₂, hFj'.2.imp fun q ⟨hq, hne⟩ => ⟨hq, by rwa [heval q hq]⟩⟩,
      fun l hi'l hlj' => (by_contra fun hnot => not_lt_of_ge (Finset.min'_le B l
        (Finset.mem_filter.2 ⟨Finset.mem_univ l, hi'l, lt_trans hlj' hj'j, hnot⟩)) hlj' :
        Guarantees S (cs l) σ₁ d₁ (r + 1)).mono hext_σ₁d₂⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    refine ⟨i', j, σ₁, d₁, hi'j, hσ₁, by rw [hsum_step]; omega, hFi', hFj₁,
      fun l hi'l hlj => by_contra fun hnot => ?_⟩
    have hlB : l ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ l, hi'l, hlj, hnot⟩
    simp [hB] at hlB

/-- Inductive forcing-interval construction for every level `r ≤ s + 1`. -/
private theorem exists_forcing_interval [Nontrivial R] {p s T : ℕ}
    {S : CNF.DuplicatorStrategy φ p} {cs : Fin (T + 1) → Finset (MvPolynomial (Literal V) R)}
    (h0ltLast : (0 : Fin (T + 1)) < Fin.last T)
    (hcs0 : cs 0 = ∅) (h1Last : (1 : MvPolynomial (Literal V) R) ∈ cs (Fin.last T))
    (hspace : ∀ l : Fin (T + 1), PC.monomialSpace (cs l) ≤ s) (r : ℕ) (hr : r ≤ s + 1) :
    ∃ (i j : Fin (T + 1)) (σ : V → Bool) (d : Finset V),
      i < j ∧ S.Mem σ d ∧
      d.card ≤ s - 1 + ∑ t ∈ Finset.range r, 2 * (s - t) ∧
      ForcesConfig (R := R) S σ d (cs i) ∧
      ForcesNotConfig (R := R) S σ d (cs j) ∧
      ∀ l : Fin (T + 1), i < l → l < j → Guarantees (R := R) S (cs l) σ d r := by
  induction r with
  | zero => exact forcing_level_zero h0ltLast hcs0 h1Last (hspace (Fin.last T))
  | succ r ih =>
    obtain ⟨i, j, σ, d, hij, hσ, hd_card, hFi, hFj, hguar⟩ := ih (by omega)
    obtain ⟨i', σ₁, d₁, hii', hi'j, hσ₁, hext₁, hd₁_card, hFi', hFj₁, hbad_all⟩ :=
      forcing_level_left_step hspace hij hσ hFi hFj hguar
    exact forcing_level_right_step hspace hii' hi'j hσ₁ hext₁ (by omega) hFi' hFj₁ hguar hbad_all

/-- **Duplicator strategies give PCR distinct-monomial space lower bounds** [Galesi, Kołodziejczyk
and Thapen][GalesiKolodziejczykThapen2025]: if Duplicator has a winning `p`-pebble strategy on a
`k`-CNF formula `φ` and `φ.toPCRPolys R` is refutable in distinct-monomial space `s` over a
nontrivial commutative ring `R`, then `p + 2 ≤ s ^ 2 + 2 * s + k`. -/
theorem CNF.DuplicatorStrategy.add_two_le_of_pcr_refutableInSpace [Fintype V] [Nontrivial R]
    {k p s : ℕ} (S : CNF.DuplicatorStrategy φ p) (hk : ∀ c ∈ φ, c.width ≤ k)
    (h : PC.RefutableInSpace (φ.toPCRPolys R) s) : p + 2 ≤ s ^ 2 + 2 * s + k := by
  classical
  have hs1 : 1 ≤ s := h.one_le
  have hk1 : 1 ≤ k := by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil φ
      (CNF.ne_nil_of_not_satisfiable (CNF.not_satisfiable_of_pcr_refutableInSpace h))
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c fun hnil =>
      let ⟨σ, d, hσ⟩ := S.nonempty
      S.not_falsifies hσ [] (hnil ▸ hc) (CNF.falsifies_nil σ d)
    exact (Finset.one_le_card.2 ⟨l, List.mem_toFinset.2 hl⟩).trans (hk c hc)
  by_contra hlt
  have hbudget : s - 1 + s * (s + 1) + max k 1 ≤ p := by
    rw [max_eq_left hk1, show s * (s + 1) = s ^ 2 + s by ring]
    omega
  obtain ⟨ms, M, hM, h1M⟩ := h
  obtain ⟨path, hhead, hlast, -⟩ := hM.exists_relSeries
  have hcs0 : path 0 = ∅ := hhead
  have hcsLast : path (Fin.last path.length) = M := hlast
  have hspace : ∀ l : Fin (path.length + 1), PC.monomialSpace (path l) ≤ s :=
    Fin.cases (by simp [hcs0]) fun i => (path.step i).choose_spec.2
  have h0ltLast : (0 : Fin (path.length + 1)) < Fin.last path.length := by
    by_contra hle
    have heq : Fin.last path.length = 0 :=
      Fin.ext (Nat.eq_zero_of_le_zero (by simpa [Fin.le_def] using hle))
    rw [heq, hcs0] at hcsLast
    simp [← hcsLast] at h1M
  obtain ⟨i, j, σ, d, hij, hσ, hd_card, hFi, hFj, hguar⟩ :=
    exists_forcing_interval (S := S) h0ltLast hcs0 (hcsLast ▸ h1M) hspace (s + 1) le_rfl
  rw [sum_range_two_mul_sub] at hd_card
  have hj_eq : j.val = i.val + 1 := by
    by_contra hne
    have hlt2 : i.val + 1 < j.val := by have : i.val < j.val := hij; omega
    let mid : Fin (path.length + 1) := ⟨i.val + 1, lt_trans hlt2 j.isLt⟩
    have hge := hguar mid (by simp [mid, Fin.lt_def]) hlt2 σ d hσ (Extends.refl σ d)
    have hle := (card_nz_le_monomialSpace (path mid) σ d).trans (hspace mid)
    omega
  let idx : Fin path.length := ⟨i.val, by have := j.isLt; omega⟩
  obtain ⟨m, hstep, -⟩ := path.step idx
  rw [show idx.castSucc = i from Fin.ext rfl, show idx.succ = j from Fin.ext (by simp [idx, hj_eq])]
    at hstep
  exact not_forcesConfig_and_forcesNotConfig_step hk hσ
    ((Nat.add_le_add_right hd_card (max k 1)).trans hbudget) hstep hFi hFj

end Forcing

/-! ### Main space–width inequality and corollaries -/

section MainTheorems

variable {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R] [Nontrivial R]

/-- **PCR distinct-monomial space bounds resolution width** [Galesi, Kołodziejczyk and
Thapen][GalesiKolodziejczykThapen2025]: if a `k`-CNF formula `φ` has a twin-variable PCR refutation
in distinct-monomial space `s` over a nontrivial commutative ring `R`, then `φ` has a resolution
refutation of width at most `s ^ 2 + 2 * s + k - 2`. -/
theorem PC.RefutableInSpace.refutableInWidth {φ : CNF V} {k s : ℕ}
    (hk : ∀ c ∈ φ, c.width ≤ k) (h : PC.RefutableInSpace (φ.toPCRPolys R) s) :
    φ.RefutableInWidth (s ^ 2 + 2 * s + k - 2) := by
  by_cases hnil : [] ∈ φ
  · exact ⟨[[]], CNF.IsProof.nil.mem hnil, List.mem_singleton_self _, by simp⟩
  · have hs1 : 1 ≤ s := h.one_le
    have hsq : 1 ≤ s ^ 2 := by nlinarith
    by_contra hw
    have hnow : ∀ c ∈ φ, c.width ≠ (s ^ 2 + 2 * s + k - 2) + 1 := fun c hc => by
      have hcw := hk c hc
      omega
    have hstrat := CNF.DuplicatorStrategy.ofNotRefutableInWidth hnow hw
    have hle := hstrat.add_two_le_of_pcr_refutableInSpace hk h
    omega

/-- **PCR distinct-monomial space bounds PCR degree quadratically** [Galesi, Kołodziejczyk and
Thapen][GalesiKolodziejczykThapen2025]: every twin-variable PCR refutation of a `k`-CNF `φ` in
distinct-monomial space `s` over a nontrivial commutative ring `R` yields a PCR refutation of
degree at most `s ^ 2 + 2 * s + k - 1`. -/
theorem PC.RefutableInSpace.pcr_refutableInDegree {φ : CNF V} {k s : ℕ}
    (hk : ∀ c ∈ φ, c.width ≤ k) (h : PC.RefutableInSpace (φ.toPCRPolys R) s) :
    PC.RefutableInDegree (φ.toPCRPolys R) (s ^ 2 + 2 * s + k - 1) := by
  have hs1 : 1 ≤ s := h.one_le
  have hsq : 1 ≤ s ^ 2 := by nlinarith
  have hdeg := (h.refutableInWidth hk).pcr_refutableInDegree (R := R)
  rwa [show s ^ 2 + 2 * s + k - 2 + 1 = s ^ 2 + 2 * s + k - 1 by omega] at hdeg

/-- **Refutations of the extended pigeonhole formula need `Ω(√n)` PCR monomial space** over every
nontrivial commutative ring `R`: if `(CNF.pigeonholeExt m n).toPCRPolys R` is refutable in
distinct-monomial space `s`, then `n ≤ (s + 1) ^ 2`. -/
theorem CNF.le_sq_of_pcr_refutableInSpace_pigeonholeExt {m n s : ℕ}
    (h : PC.RefutableInSpace ((CNF.pigeonholeExt m n).toPCRPolys R) s) : n ≤ (s + 1) ^ 2 := by
  have hw := CNF.le_of_refutableInWidth_pigeonholeExt
    (h.refutableInWidth fun _ hc => CNF.width_le_three_of_mem_pigeonholeExt hc)
  have : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
  omega

end MainTheorems

/-! ### Tseitin formulas on expanders -/

namespace Tseitin

section Multigraph

variable {V E R : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [CommRing R] [Nontrivial R] {ends : E → Sym2 V} {χ : V → Bool}

/-- **PCR monomial-space lower bound for Tseitin formulas on multigraphs**: on a connected
multigraph with at least two vertices whose vertices have at most `k` non-loop incident edges,
every PCR refutation in distinct-monomial space `s` over any nontrivial commutative ring satisfies
`minBalancedCut ends ≤ s ^ 2 + 2 * s + k - 2`. -/
theorem minBalancedCut_le_of_pcr_refutableInSpace (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV : 2 ≤ Fintype.card V) {k s : ℕ} (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k)
    (h : PC.RefutableInSpace ((CNF.tseitinFormula ends χ).toPCRPolys R) s) :
    Multigraph.minBalancedCut ends ≤ ((s ^ 2 + 2 * s + k - 2 : ℕ) : ℕ∞) :=
  minBalancedCut_le_of_refutableInWidth hG hV <| h.refutableInWidth fun _ hc =>
    (List.toFinset_card_le _).trans (CNF.length_le_of_mem_tseitinFormula hk hc)

end Multigraph

section RotationMap

variable {V D R : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  [CommRing R] [Nontrivial R] (G : RotationMap V D)

/-- **PCR monomial-space lower bound for Tseitin formulas on rotation maps**: if `0 < h(G)`,
every PCR refutation of a Tseitin formula on `G` in distinct-monomial space `s` over any
nontrivial commutative ring satisfies `h(G) * |V| / 3 + 2 ≤ s ^ 2 + 2 * s + |D|`. -/
theorem edgeExpansion_mul_card_div_three_add_two_le_of_pcr_refutableInSpace
    (hG : 0 < G.edgeExpansion) {χ : V → Bool} {s : ℕ}
    (h : PC.RefutableInSpace ((CNF.tseitinFormula G.edgeEnds χ).toPCRPolys R) s) :
    G.edgeExpansion * Fintype.card V / 3 + 2 ≤ (s : ℝ) ^ 2 + 2 * s + Fintype.card D := by
  have hc : (Multigraph.toSimpleGraph G.edgeEnds).Connected :=
    G.toSimpleGraph_edgeEnds ▸ G.connected_toSimpleGraph_of_edgeExpansion_pos hG
  have he := G.edgeExpansion_mul_card_div_three_le_of_minBalancedCut_le
    (minBalancedCut_le_of_pcr_refutableInSpace hc (G.two_le_card_of_edgeExpansion_pos hG)
      G.card_incidence_edgeEnds_le h)
  have hs1 : 1 ≤ s := h.one_le
  have hsq : 1 ≤ s ^ 2 := by nlinarith
  have hnat : (s ^ 2 + 2 * s + Fintype.card D - 2) + 2 = s ^ 2 + 2 * s + Fintype.card D := by
    omega
  cast_linarith

end RotationMap

end Tseitin

namespace CNF

universe u

/-- **Unsatisfiable constant-width CNFs with `O(n)` variables need `Ω(√n)` PCR monomial space
over every nontrivial commutative ring** [Galesi, Kołodziejczyk and
Thapen][GalesiKolodziejczykThapen2025] [Ben-Sasson and Wigderson][BenSassonWigderson2001]: for every
`n ≥ 4392000`, there is an unsatisfiable `120`-CNF on at most `120 n` variables with at most
`2 ^ 120 · n` clauses whose PCR refutations in distinct-monomial space `s` over any nontrivial
commutative ring `R` satisfy `n ≤ 108000 * s ^ 2`. -/
theorem exists_forall_pcr_refutableInSpace_le :
    ∀ n ≥ 4392000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ (R : Type u) [CommRing R] [Nontrivial R] (s : ℕ),
        PC.RefutableInSpace (φ.toPCRPolys R) s → n ≤ 108000 * s ^ 2 := by
  intro n hn
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, -, hw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  refine ⟨m, hm, tseitinFormula ends χ, hlen, hw, hunsat, fun R _ _ s hs => ?_⟩
  have hs1 : 1 ≤ s := hs.one_le
  have hsq : s ≤ s ^ 2 := by nlinarith
  have hcut := Tseitin.minBalancedCut_le_of_pcr_refutableInSpace hG
    (by simpa using (by omega : 2 ≤ n)) hdeg hs
  have hle : (n : ℕ∞) ≤ ((18000 * (s ^ 2 + 2 * s + 120 - 2) : ℕ) : ℕ∞) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using he.trans (by gcongr)
  have hnat : n ≤ 18000 * (s ^ 2 + 2 * s + 120 - 2) := Nat.cast_le.1 hle
  omega

end CNF

end Cslib.Logic.PL
