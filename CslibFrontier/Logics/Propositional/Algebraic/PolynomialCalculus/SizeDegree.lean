/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Restriction
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Support
import CslibFrontier.Foundations.Data.MvPolynomial.SubstituteOne
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.Nat.SubPow
import CslibFrontier.Tactic.LinarithCast

/-!
# The size–degree tradeoff of polynomial calculus

A polynomial calculus refutation of small size can be replaced by one of low degree
[ImpagliazzoPudlakSgall1999]. Let `F` be a system of polynomials over a commutative ring in `N`
variables, containing the Boolean axiom `X i ^ 2 - X i` of every variable, with all inputs of
degree at most `d₀`. If `F` has a refutation of size `S` (`Cslib.Logic.PL.PC.size`, the sum of the
numbers of monomials of the lines), then it has a refutation of degree at most
`d₀ + 2 ⌊√(N ln S)⌋ + 2`
(`Cslib.Logic.PL.PC.IsProof.refutableInDegree_add_sqrt_log_size`). Hence, if every refutation of
`F` has degree at least `D ≥ d₀ + 2`, every refutation has size at least
`exp ((D - d₀ - 2) ^ 2 / (4 N))` (`Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size`), and along any
family of systems with `D - d₀ → ∞` one has `(D - d₀) ^ 2 / N = O(ln S)`
(`Cslib.Logic.PL.PC.isBigO_sq_sub_div_card_log_size`).

**Polynomial calculus resolution.** PCR is polynomial calculus on the twin variables `Literal V`
with the inputs `Cslib.Logic.PL.PCR.axioms`, which contain the Boolean axiom of every literal
(`Cslib.Logic.PL.PCR.boolAxiom_mem_axioms`). So every statement here applies to PCR refutations,
with `N` the number of literals, that is, twice the number of original variables.

## Source mapping

Theorem numbers are those of the ECCC preprint TR97-042 of [ImpagliazzoPudlakSgall1999].

* Theorem 5.2 states that a refutation with `M` nonzero monomials of a system of degree at most
  `d` in `n` variables, with the Boolean axioms among the inputs, gives a refutation of degree
  `O(d + √(n log M))`. Here `M` is the size, which counts a monomial once for every line in which
  it occurs, and the bound has the explicit form above. The finite statement behind it,
  `Cslib.Logic.PL.PC.IsProof.refutableInDegree_of_card_mul_pow_lt`, counts only distinct monomials
  with many variables. Their number is at most the size, since distinct lines are already counted
  separately in it (`Cslib.Logic.PL.PC.sum_support_card_le_size`). The source states the same
  induction with the bound `1 + b - log_{1 - b/n} S`.
* Corollary 5.3 states `M ≥ 2 ^ Ω(d ^ 2 / n)` for systems of constant input degree whose minimum
  refutation degree is `d`. The asymptotic theorem here also allows the input degree to vary, with
  `D - d₀` in place of `d`.
* The coefficients of the source form a field; here they form a commutative ring.

The same relation, for polynomial calculus and PCR, is Theorem 2.3 of Mikša and Nordström
[MiksaNordstrom2024].

## Proof

Call a monomial *large* if it has at least `b` distinct variables. Induction on the set of variables
of the refutation. Without large monomials, multilinearization gives a refutation of degree
`max b d₀` (`Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt`). Otherwise some
variable `x` occurs in at least a `b / N` fraction of the large monomials. The restriction `x := 0`
removes these, and the restriction `x := 1` creates no new large monomials. Both restrictions have
fewer variables, and `Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update` combines their
refutations, at the price of one degree for every removal.

## Main results

* `Cslib.Logic.PL.PC.IsProof.refutableInDegree_of_card_mul_pow_lt`: if `M` large monomials
  satisfy `M (N - b) ^ k < N ^ k`, there is a refutation of degree `max b d₀ + k`.
* `Cslib.Logic.PL.PC.IsProof.refutableInDegree_add_sqrt_log_size`: Theorem 5.2 of the source,
  with explicit constants.
* `Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size`: the size lower bound from a degree lower bound.
* `Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size_of_restrict`: the same through a substitution of
  variables and constants, which does not increase the size of a refutation.
* `Cslib.Logic.PL.PC.isBigO_sq_sub_div_card_log_size`: Corollary 5.3 of the source.

## References

* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024]
-/

public section

namespace Cslib.Logic.PL.PC

open Finset MvPolynomial Cslib.Logic.PL.Algebraic Filter Asymptotics
open Cslib.ForMathlib.MvPolynomial (exists_mem_support_of_mem_support_aeval_update_X_C)
open Cslib.ForMathlib.Nat (mul_pow_lt_pow_of_mul_le mul_sub_pow_lt_pow_of_mul_log_lt
  ne_zero_of_mul_sub_pow_lt_pow)

variable {σ R : Type*} [CommRing R]

/-- Some variable occurs in a large fraction of a set of monomials with many variables. -/
private theorem exists_mul_card_le_mul_card_filter [DecidableEq σ] {A : Finset σ}
    {M : Finset (σ →₀ ℕ)} {b : ℕ} (hM : M.Nonempty)
    (h : ∀ m ∈ M, b ≤ #m.support ∧ m.support ⊆ A) (hb : b ≠ 0) :
    ∃ x ∈ A, b * #M ≤ #A * #{m ∈ M | x ∈ m.support} := by
  obtain ⟨m₀, hm₀⟩ := hM
  refine exists_le_of_sum_le
    ((card_pos.1 ((Nat.pos_of_ne_zero hb).trans_le (h m₀ hm₀).1)).mono (h m₀ hm₀).2) ?_
  simp only [sum_const, smul_eq_mul, ← mul_sum, card_filter, Nat.mul_comm b]
  rw [sum_comm]
  exact Nat.mul_le_mul_left _ <| smul_eq_mul (a := #M) (b := b) ▸
    Finset.card_nsmul_le_sum M _ b fun m hm => by
      simpa only [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (h m hm).2] using (h m hm).1

open scoped Classical in
/-- The data of the induction pass to the restriction of a variable to a constant. -/
private theorem restrict_aeval_update [DecidableEq σ] {F ls : List (MvPolynomial σ R)}
    {A : Finset σ} {M : Finset (σ →₀ ℕ)} {b d₀ : ℕ} (x : σ) (c : R) (h : IsProof F ls)
    (h1 : 1 ∈ ls) (hvars : ∀ p ∈ ls, ∀ m ∈ p.support, m.support ⊆ A)
    (hbool : ∀ y ∈ A, boolAxiom y ∈ F) (hF : ∀ f ∈ F, f.totalDegree ≤ d₀)
    (hM : ∀ p ∈ ls, ∀ m ∈ p.support, b ≤ #m.support → m ∈ M) :
    let ρ := aeval (R := R) (Function.update (X : σ → MvPolynomial σ R) x (C c))
    IsProof (F.map ρ) (ls.map ρ) ∧ 1 ∈ ls.map ρ ∧
      (∀ p ∈ ls.map ρ, ∀ m ∈ p.support, m.support ⊆ A.erase x) ∧
      (∀ y ∈ A.erase x, boolAxiom y ∈ F.map ρ) ∧ (∀ f ∈ F.map ρ, f.totalDegree ≤ d₀) ∧
      ∀ p ∈ ls.map ρ, ∀ m ∈ p.support, b ≤ #m.support →
        m ∈ (M.filter fun n : σ →₀ ℕ => c ^ n x ≠ 0).image (Finsupp.erase x) := by
  intro ρ
  refine ⟨h.map_aeval fun v =>
      if hv : v = x then .inr ⟨c, by simp [hv]⟩ else .inl ⟨v, by simp [hv]⟩,
    List.mem_map.2 ⟨1, h1, map_one ρ⟩,
    List.forall_mem_map.2 fun p hp m hm =>
      let ⟨n, hn, hmn, _⟩ := exists_mem_support_of_mem_support_aeval_update_X_C hm
      hmn ▸ (Finsupp.support_erase (a := x) (f := n)).symm ▸ erase_subset_erase x (hvars p hp n hn),
    fun y hy => List.mem_map.2 ⟨_, hbool y (mem_erase.1 hy).2,
      by simp [ρ, boolAxiom, Function.update_of_ne (mem_erase.1 hy).1]⟩,
    List.forall_mem_map.2 fun f hf => (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le
      (fun v => if hv : v = x then by simp [hv] else by simpa [hv] using totalDegree_X_le v)
      f).trans (hF f hf),
    List.forall_mem_map.2 fun p hp m hm hb =>
      let ⟨n, hn, hmn, hc⟩ := exists_mem_support_of_mem_support_aeval_update_X_C hm
      hmn ▸ mem_image_of_mem _ (mem_filter.2 ⟨hM p hp n hn
        (hb.trans (card_le_card (hmn ▸ (Finsupp.support_erase (a := x) (f := n)).symm ▸
          erase_subset x _))), hc⟩)⟩

/-- The induction behind the tradeoff, over the set `A` of variables of the refutation, with the
number `N` of variables of the original system fixed. -/
private theorem refutableInDegree_of_vars_subset {N b d₀ : ℕ} (A : Finset σ) (hAN : #A ≤ N)
    {F ls : List (MvPolynomial σ R)} {M : Finset (σ →₀ ℕ)} {k : ℕ} (h : IsProof F ls)
    (h1 : 1 ∈ ls) (hvars : ∀ p ∈ ls, ∀ m ∈ p.support, m.support ⊆ A)
    (hbool : ∀ x ∈ A, boolAxiom x ∈ F) (hF : ∀ f ∈ F, f.totalDegree ≤ d₀)
    (hM : ∀ p ∈ ls, ∀ m ∈ p.support, b ≤ #m.support → m ∈ M) (hlt : #M * (N - b) ^ k < N ^ k) :
    RefutableInDegree F (max b d₀ + k) := by
  classical
  induction A using Finset.strongInduction generalizing F ls M k with
  | H A ih =>
    set L := {m ∈ M | b ≤ #m.support ∧ m.support ⊆ A}
    have hL : ∀ p ∈ ls, ∀ m ∈ p.support, b ≤ #m.support → m ∈ L := fun p hp m hm hb =>
      mem_filter.2 ⟨hM p hp m hm hb, hb, hvars p hp m hm⟩
    have hLlt : #L * (N - b) ^ k < N ^ k :=
      (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans_lt hlt
    rcases L.eq_empty_or_nonempty with hempty | hne
    · exact RefutableInDegree.mono (h.exists_degree_le_of_card_support_lt (b := b) (d := d₀) h1
        (fun p hp m hm => not_le.1 fun hb => by simpa [hempty] using hL p hp m hm hb)
        (fun p hp x hx =>
          let ⟨m, hm, hxm⟩ := (mem_vars_iff_mem_support x).1 hx
          hbool x (hvars p hp m hm hxm)) hF (by simp)) (List.Subset.refl _) (Nat.le_add_right _ _)
    obtain ⟨hb, hk⟩ := ne_zero_of_mul_sub_pow_lt_pow hne.card_pos hLlt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    obtain ⟨x, hx, hcount⟩ :=
      exists_mul_card_le_mul_card_filter hne (fun _ hm => (mem_filter.1 hm).2) hb
    let Lc (c : R) := (L.filter fun m : σ →₀ ℕ => c ^ m x ≠ 0).image (Finsupp.erase x)
    have step c j (hj : #(Lc c) * (N - b) ^ j < N ^ j) :=
      let ⟨hp, h1', hv, hbl, hdg, hcov⟩ := restrict_aeval_update x c h h1 hvars hbool hF hL
      ih _ (erase_ssubset hx) ((card_le_card (erase_subset _ _)).trans hAN) hp h1' hv hbl hdg
        hcov hj
    exact .of_aeval_update (hbool x hx)
      (fun f hf => (hF f hf).trans (Nat.le_add_right_of_le (le_max_right b d₀)))
      (C_0 (R := R) ▸ step 0 k (mul_pow_lt_pow_of_mul_le (s := #L) (Nat.sub_mul N b #L ▸
        Nat.le_sub_of_add_le (by
          have hsub : #(Lc 0) ≤ #{m ∈ L | x ∉ m.support} := card_image_le.trans <| card_le_card <|
            monotone_filter_right _ fun _ _ hm hmem =>
              hm (zero_pow (Finsupp.mem_support_iff.1 hmem))
          nlinarith [card_filter_add_card_filter_not (s := L) fun m => x ∈ m.support,
            hcount.trans (Nat.mul_le_mul_right _ hAN)])) hLlt))
      (C_1 (R := R) ▸ step 1 (k + 1)
        ((Nat.mul_le_mul_right _ (card_image_le.trans (card_filter_le _ _))).trans_lt hLlt))

/-- **The size–degree tradeoff, finite form** (the induction in the proof of Theorem 5.2 of the
ECCC preprint TR97-042 of [ImpagliazzoPudlakSgall1999]). Let `F` contain the Boolean axiom of each
of its `N` variables and have inputs of degree at most `d₀`, and let `M` contain every monomial
with at least `b` distinct variables that occurs in a line of a given refutation. If
`#M * (N - b) ^ k < N ^ k`, then `F` is refutable in degree `max b d₀ + k`. -/
theorem IsProof.refutableInDegree_of_card_mul_pow_lt [Fintype σ] {F ls : List (MvPolynomial σ R)}
    {M : Finset (σ →₀ ℕ)} {b k d₀ : ℕ} (h : IsProof F ls) (h1 : 1 ∈ ls)
    (hbool : ∀ x, boolAxiom x ∈ F) (hF : ∀ f ∈ F, f.totalDegree ≤ d₀)
    (hM : ∀ p ∈ ls, ∀ m ∈ p.support, b ≤ #m.support → m ∈ M)
    (hlt : #M * (Fintype.card σ - b) ^ k < Fintype.card σ ^ k) :
    RefutableInDegree F (max b d₀ + k) :=
  refutableInDegree_of_vars_subset univ card_univ.le h h1 (fun _ _ _ _ => subset_univ _)
    (fun x _ => hbool x) hF hM hlt

/-- **The size–degree tradeoff** (Theorem 5.2 of the ECCC preprint TR97-042 of
[ImpagliazzoPudlakSgall1999], with explicit constants). Let `F` contain the Boolean axiom of each of
its `N` variables and have inputs of degree at most `d₀`. A refutation of size `S` gives a
refutation of degree at most `d₀ + 2 ⌊√(N ln S)⌋ + 2`. -/
theorem IsProof.refutableInDegree_add_sqrt_log_size [Fintype σ] {F ls : List (MvPolynomial σ R)}
    {d₀ : ℕ} (h : IsProof F ls) (h1 : 1 ∈ ls) (hbool : ∀ x, boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d₀) :
    RefutableInDegree F (d₀ + 2 * ⌊√(Fintype.card σ * Real.log (size ls))⌋₊ + 2) := by
  classical
  set t := ⌊√(Fintype.card σ * Real.log (size ls))⌋₊
  set M := {m ∈ ls.toFinset.biUnion support | t + 1 ≤ #m.support}
  refine (h.refutableInDegree_of_card_mul_pow_lt (M := M) (b := t + 1)
    (k := if M = ∅ then 0 else t + 1) h1 hbool hF
    (fun p hp m hm hb => mem_filter.2 ⟨mem_biUnion.2 ⟨p, List.mem_toFinset.2 hp, hm⟩, hb⟩)
    ?_).mono (List.Subset.refl _) (by split_ifs <;> omega)
  split_ifs with hM
  · simp [hM]
  obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty hM
  refine (Nat.mul_le_mul_right _ <| (card_filter_le _ _).trans <| card_biUnion_le.trans <|
    sum_support_card_le_size _ fun _ hp => List.mem_toFinset.1 hp).trans_lt
    (mul_sub_pow_lt_pow_of_mul_log_lt ((mem_filter.1 hm).2.trans (card_le_univ _)) <| by
      exact_mod_cast (sq ((t : ℝ) + 1) ▸ (Real.sqrt_lt' (by positivity)).1
        (Nat.lt_floor_add_one √(Fintype.card σ * Real.log (size ls)))))

/-- **Size lower bounds from degree lower bounds** (Corollary 5.3 of the ECCC preprint TR97-042 of
[ImpagliazzoPudlakSgall1999], with explicit constants). Let `F` contain the Boolean axiom of each
of its `N` variables and have inputs of degree at most `d₀`, and suppose every refutation of `F`
has degree at least `D ≥ d₀ + 2`. Then every refutation of `F` has size at least
`exp ((D - d₀ - 2) ^ 2 / (4 N))`. -/
theorem IsProof.exp_sq_div_le_size [Fintype σ] {F ls : List (MvPolynomial σ R)} {d₀ D : ℕ}
    (h : IsProof F ls) (h1 : 1 ∈ ls) (hbool : ∀ x, boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d₀) (hD : ∀ e, RefutableInDegree F e → D ≤ e)
    (hgap : d₀ + 2 ≤ D) :
    Real.exp (((D : ℝ) - d₀ - 2) ^ 2 / (4 * Fintype.card σ)) ≤ size ls := by
  have hS : 0 < size ls := Nat.pos_of_ne_zero fun h0 => absurd
    (hD 0 ⟨ls, h, h1, degree_le_iff.2 fun p hp =>
      (support_eq_empty.1 (card_eq_zero.1
        (List.sum_eq_zero_iff.1 h0 _ (List.mem_map.2 ⟨p, hp, rfl⟩)))).symm ▸ totalDegree_zero.le⟩)
    (by omega)
  have hup := hD _ (h.refutableInDegree_add_sqrt_log_size h1 hbool hF)
  have hlog := Real.log_natCast_nonneg (size ls)
  have ht := Nat.floor_le (Real.sqrt_nonneg (Fintype.card σ * Real.log (size ls)))
  refine (Real.exp_le_exp.2 (div_le_of_le_mul₀ (by positivity) hlog ?_)).trans_eq
    (Real.exp_log (Nat.cast_pos.2 hS))
  nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Fintype.card σ * Real.log (size ls)),
    show (0 : ℝ) ≤ D - d₀ - 2 by cast_linarith,
    show (D : ℝ) - d₀ - 2 ≤ 2 * √(Fintype.card σ * Real.log (size ls)) by cast_linarith]

/-- **A size lower bound through a substitution.** Let `ls` be a polynomial calculus refutation of
`F₁`, and let `g` substitute a variable or a constant for every variable, so that every input of
`F₁` becomes `0` or an input of `F₂`, and every variable of `τ` has its Boolean axiom among the
images. If every refutation of `F₂` has degree at least `D`, and the inputs of `F₂` have degree at
most `d₀`, then `ls` has at least `exp ((D - d₀ - 2) ^ 2 / (4 N))` monomials, where `N` is the
number of variables of `τ`. -/
theorem IsProof.exp_sq_div_le_size_of_restrict {τ : Type*} [Nontrivial R] [Fintype τ]
    {F₁ ls : List (MvPolynomial σ R)} {F₂ : List (MvPolynomial τ R)} {g : σ → MvPolynomial τ R}
    {d₀ D : ℕ} (h : IsProof F₁ ls) (h1 : 1 ∈ ls) (hg : ∀ v, (∃ w, g v = X w) ∨ ∃ c, g v = C c)
    (hmap : ∀ f ∈ F₁, aeval g f = 0 ∨ aeval g f ∈ F₂)
    (hbool : ∀ y : τ, ∃ f ∈ F₁, aeval g f = boolAxiom y)
    (hF : ∀ f ∈ F₂, f.totalDegree ≤ d₀) (hD : ∀ e, RefutableInDegree F₂ e → D ≤ e)
    (hgap : d₀ + 2 ≤ D) :
    Real.exp (((D : ℝ) - d₀ - 2) ^ 2 / (4 * Fintype.card τ)) ≤ size ls := by
  have hmap' : ∀ f ∈ F₁.map (aeval g), f = 0 ∨ f ∈ F₂ := fun f hf => by
    obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
    exact hmap f' hf'
  refine ((h.map_aeval hg).exp_sq_div_le_size (List.mem_map.2 ⟨1, h1, map_one _⟩)
    (fun y => by
      obtain ⟨f, hf, hfy⟩ := hbool y
      exact List.mem_map.2 ⟨f, hf, hfy⟩)
    (fun f hf => by
      rcases hmap' f hf with rfl | hf2
      · simp
      · exact hF f hf2)
    (fun e he => hD e (he.of_forall_eq_zero_or_mem hmap')) hgap).trans (Nat.cast_le.2 ?_)
  simp only [size, List.map_map]
  exact List.sum_le_sum fun p _ => Cslib.ForMathlib.MvPolynomial.card_support_aeval_le hg p

/-- **The size–degree tradeoff, asymptotically** (Corollary 5.3 of the ECCC preprint TR97-042 of
[ImpagliazzoPudlakSgall1999]). Consider a family of systems containing the Boolean axioms of their
variables, with inputs of degree at most `d₀ i`, all of whose refutations have degree at least
`D i`, and given refutations of them. If `D i - d₀ i → ∞`, then `(D - d₀) ^ 2 / N = O(ln S)`, where
`N i` is the number of variables and `S i` the size of the refutation. -/
theorem isBigO_sq_sub_div_card_log_size {ι : Type*} {l : Filter ι} {σ R : ι → Type*}
    [∀ i, Fintype (σ i)] [∀ i, CommRing (R i)] {F ls : ∀ i, List (MvPolynomial (σ i) (R i))}
    {d₀ D : ι → ℕ} (h : ∀ i, IsProof (F i) (ls i)) (h1 : ∀ i, 1 ∈ ls i)
    (hbool : ∀ i x, boolAxiom x ∈ F i) (hF : ∀ i, ∀ f ∈ F i, f.totalDegree ≤ d₀ i)
    (hD : ∀ i e, RefutableInDegree (F i) e → D i ≤ e)
    (hgap : Tendsto (fun i => D i - d₀ i) l atTop) :
    (fun i => ((D i : ℝ) - d₀ i) ^ 2 / Fintype.card (σ i)) =O[l]
      fun i => Real.log (size (ls i)) := by
  refine IsBigO.of_bound 16 <| (hgap.eventually_ge_atTop 4).mono fun i hi => ?_
  have hlow := (h i).exp_sq_div_le_size (h1 i) (hbool i) (hF i) (hD i) (by omega)
  rw [← Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hlow)] at hlow
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
  exact (div_le_div_of_nonneg_right (by cast_nlinarith [show d₀ i + 4 ≤ D i by omega] :
    ((D i : ℝ) - d₀ i) ^ 2 ≤ 4 * ((D i : ℝ) - d₀ i - 2) ^ 2) (Nat.cast_nonneg _)).trans
    (by linarith [show 4 * ((D i : ℝ) - d₀ i - 2) ^ 2 / Fintype.card (σ i) =
      16 * (((D i : ℝ) - d₀ i - 2) ^ 2 / (4 * Fintype.card (σ i))) by ring])

end Cslib.Logic.PL.PC
