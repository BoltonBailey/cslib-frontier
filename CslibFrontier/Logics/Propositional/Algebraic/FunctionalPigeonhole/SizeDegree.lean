/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.Pigeonhole
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.SubstituteOne
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.Nat.SubPow
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.Degree
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Restriction
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Size lower bounds for the algebraic functional pigeonhole principle

A polynomial calculus refutation of `algFPHP m n R` of size `S` (`Cslib.Logic.PL.PC.size`, the sum
of the numbers of monomials of the lines) gives one of degree at most `2 ⌊√(2 n ln S)⌋ + 2`
(`Cslib.Logic.PL.Algebraic.pc_refutableInDegree_algFPHP_sqrt_log_size`). The bound depends on the
number `n` of holes only, whereas the general size–degree tradeoff
(`Cslib.Logic.PL.PC.IsProof.refutableInDegree_add_sqrt_log_size`) pays for all `m n` variables.
With the degree lower bound `⌈n / 2⌉ + 1`
(`Cslib.Logic.PL.Algebraic.le_of_pc_refutableInDegree_algFPHP`), every refutation over a
nontrivial commutative ring, with `n ≥ 2` holes and any number `m` of pigeons, has size at least
`exp ((n - 2) ^ 2 / (32 n))`
(`Cslib.Logic.PL.Algebraic.exp_sq_div_le_size_of_isProof_algFPHP`), so `2 ^ Ω(n)`
(`Cslib.Logic.PL.Algebraic.isBigO_natCast_log_size_of_isProof_algFPHP`).

## Source mapping

Theorem numbers are those of the ECCC preprint TR97-042 of [ImpagliazzoPudlakSgall1999]. Its
`PHP^m_n` (Definition 1.2), with the Boolean axioms that its Section 1 assumes, is the system here
with each unordered pair of colliding variables once.

* Theorem 5.6 states that a refutation with `M` nonzero monomials gives one of degree
  `O(√(n log M))`. Here `M` is the size, which counts a monomial once for every line in which it
  occurs, and the bound has the explicit form above. The source's coefficients form a field; here
  they form a commutative ring.
* Corollary 5.7 states that every refutation over a field has `2 ^ Ω(n)` monomials.

## Proof

Call a monomial *large* if it has variables in at least `b` distinct holes, and *live* if no product
of distinct variables of it is an input. Induction on the set of variables of the refutation, with
the Boolean axioms and the products of two variables sharing a pigeon or a hole among the inputs.
Without live large monomials, every monomial has fewer than `b` distinct variables or is divisible
by a monomial input, and degree reduction
(`Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt_or_prod_mem`) applies. Otherwise
some hole occurs in a share `b / n` of the live large monomials; take a variable `x` of one of them
in that hole. If `x` occurs in a share `b / (2 n)`, the restriction `x := 0` removes those
monomials. If it does not, the restriction `x := 1` turns the collision products with `x` into
inputs, which makes the monomials with the hole but without `x` dead. Either way one of the two
restrictions loses a share `b / (2 n)`, the other one loses nothing, and case analysis on `x`
(`Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update` or `of_aeval_update_one`) combines their
refutations, at the price of one degree for every share removed.

## Main results

* `Cslib.Logic.PL.Algebraic.pc_refutableInDegree_algFPHP_sqrt_log_size`: the tradeoff,
  Theorem 5.6 of the source with explicit constants.
* `Cslib.Logic.PL.Algebraic.exp_sq_div_le_size_of_isProof_algFPHP`: the exponential size lower
  bound, Corollary 5.7 of the source with explicit constants.
* `Cslib.Logic.PL.Algebraic.isBigO_natCast_log_size_of_isProof_algFPHP`: its asymptotic form.

## References

* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
-/

public section

namespace Cslib.Logic.PL.Algebraic

open Finset MvPolynomial Filter Asymptotics
open Cslib.ForMathlib.MvPolynomial (exists_mem_support_of_mem_support_aeval_update_X_C)
open Cslib.ForMathlib.Nat (mul_pow_lt_pow_of_mul_le mul_sub_pow_lt_pow_of_mul_log_lt
  ne_zero_of_mul_sub_pow_lt_pow)

variable {m n : ℕ} {R : Type*} [CommRing R]

open Classical in
/-- The monomials of the lines `ls` with variables in at least `b` distinct holes of which no
product of distinct variables is an input of `F`. -/
private noncomputable def liveLarge (F ls : List (MvPolynomial (Fin m × Fin n) R)) (b : ℕ) :
    Finset (Fin m × Fin n →₀ ℕ) :=
  {s ∈ ls.toFinset.biUnion support |
    b ≤ #(s.support.image Prod.snd) ∧ ∀ t ⊆ s.support, ∏ v ∈ t, X v ∉ F}

private theorem mem_liveLarge {F ls : List (MvPolynomial (Fin m × Fin n) R)} {b : ℕ}
    {s : Fin m × Fin n →₀ ℕ} :
    s ∈ liveLarge F ls b ↔ (∃ p ∈ ls, s ∈ p.support) ∧ b ≤ #(s.support.image Prod.snd) ∧
      ∀ t ⊆ s.support, ∏ v ∈ t, X v ∉ F := by
  classical simp [liveLarge]

/-- The data of the induction behind the tradeoff: a refutation in the variables `A`, from inputs
of degree at most `2` that contain the Boolean axiom of each of these variables and the product of
any two of them sharing a pigeon or a hole. -/
private structure GridRefutation (A : Finset (Fin m × Fin n))
    (F ls : List (MvPolynomial (Fin m × Fin n) R)) : Prop where
  isProof : PC.IsProof F ls
  one_mem : 1 ∈ ls
  support_subset : ∀ p ∈ ls, ∀ s ∈ p.support, s.support ⊆ A
  boolAxiom_mem : ∀ v ∈ A, boolAxiom v ∈ F
  mul_mem : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → v.1 = w.1 ∨ v.2 = w.2 → X v * X w ∈ F
  totalDegree_le : ∀ f ∈ F, f.totalDegree ≤ 2

/-- Restricting a variable to `0` or `1` preserves the data, and every live large monomial of the
restricted refutation comes from one of the original refutation by removing the variable. -/
private theorem GridRefutation.restrict {A : Finset (Fin m × Fin n)}
    {F ls : List (MvPolynomial (Fin m × Fin n) R)} (h : GridRefutation A F ls)
    (x : Fin m × Fin n) {c : R} (hc : c = 0 ∨ c = 1) :
    let ρ := aeval (R := R)
      (Function.update (X : Fin m × Fin n → MvPolynomial (Fin m × Fin n) R) x (C c))
    GridRefutation (A.erase x) (F.map ρ) (ls.map ρ) ∧
      ∀ b, ∀ s' ∈ liveLarge (F.map ρ) (ls.map ρ) b,
        ∃ s ∈ liveLarge F ls b, s.erase x = s' ∧ c ^ s x ≠ 0 := by
  classical
  intro ρ
  have hX : ∀ v ≠ x, ρ (X v) = X v := fun v hv => by simp [ρ, hv]
  refine ⟨⟨h.isProof.map_aeval fun v =>
      if hv : v = x then .inr ⟨c, hv ▸ Function.update_self ..⟩
      else .inl ⟨v, Function.update_of_ne hv ..⟩,
    List.mem_map.2 ⟨1, h.one_mem, map_one ρ⟩,
    List.forall_mem_map.2 fun p hp s hs => by
      obtain ⟨u, hu, rfl, -⟩ := exists_mem_support_of_mem_support_aeval_update_X_C hs
      exact (Finsupp.support_erase (f := u)).symm ▸
        erase_subset_erase x (h.support_subset p hp u hu),
    fun v hv => List.mem_map.2 ⟨_, h.boolAxiom_mem v (mem_erase.1 hv).2,
      by simp [boolAxiom, hX v (mem_erase.1 hv).1]⟩,
    fun v hv w hw hne hline => List.mem_map.2 ⟨_,
      h.mul_mem v (mem_erase.1 hv).2 w (mem_erase.1 hw).2 hne hline,
      by rw [map_mul, hX v (mem_erase.1 hv).1, hX w (mem_erase.1 hw).1]⟩,
    List.forall_mem_map.2 fun f hf => (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le
      (fun v => by by_cases hv : v = x <;> simp [hv, totalDegree_X_le]) f).trans
        (h.totalDegree_le f hf)⟩, fun b s' hs' => ?_⟩
  obtain ⟨⟨p', hp', hs'p⟩, hholes, hlive⟩ := mem_liveLarge.1 hs'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
  obtain ⟨s, hs, rfl, hcs⟩ := exists_mem_support_of_mem_support_aeval_update_X_C hs'p
  refine ⟨s, mem_liveLarge.2 ⟨⟨p, hp, hs⟩,
    hholes.trans (card_le_card (image_subset_image ((Finsupp.support_erase (f := s)).symm ▸
      erase_subset ..))),
    fun t ht htF => hlive (t.erase x)
      ((Finsupp.support_erase (f := s)).symm ▸ erase_subset_erase x ht)
      (List.mem_map.2 ⟨_, htF, ?_⟩)⟩, rfl, hcs⟩
  have hprod (u : Finset (Fin m × Fin n)) (hu : x ∉ u) : ρ (∏ v ∈ u, X v) = ∏ v ∈ u, X v :=
    (map_prod ..).trans (prod_congr rfl fun v hv => hX v (ne_of_mem_of_not_mem hv hu))
  by_cases hxt : x ∈ t
  · have hc1 : c = 1 := hc.resolve_left fun h0 =>
      hcs (by simp [h0, zero_pow (Finsupp.mem_support_iff.1 (ht hxt))])
    rw [← mul_prod_erase t _ hxt, map_mul, show ρ (X x) = 1 by simp [ρ, hc1], one_mul,
      hprod _ (notMem_erase x t)]
  · rw [erase_eq_of_notMem hxt, hprod t hxt]

/-- Some hole occurs in a share `b / n` of a set of monomials with variables in at least `b`
distinct holes. -/
private theorem exists_mul_card_le_mul_card_filter_hole {L : Finset (Fin m × Fin n →₀ ℕ)} {b : ℕ}
    (hL : L.Nonempty) (hb : b ≠ 0) (h : ∀ s ∈ L, b ≤ #(s.support.image Prod.snd)) :
    ∃ j : Fin n, b * #L ≤ n * #{s ∈ L | j ∈ s.support.image Prod.snd} := by
  classical
  obtain ⟨s, hs⟩ := hL
  obtain ⟨j₀, -⟩ := card_pos.1 ((Nat.pos_of_ne_zero hb).trans_le (h s hs))
  have hsum : b * #L ≤ ∑ j : Fin n, #{s ∈ L | j ∈ s.support.image Prod.snd} := by
    calc b * #L = ∑ _s ∈ L, b := by simp [Nat.mul_comm]
      _ ≤ ∑ s ∈ L, #(s.support.image Prod.snd) := sum_le_sum h
      _ = ∑ j : Fin n, #{s ∈ L | j ∈ s.support.image Prod.snd} := by
        simp_rw [card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun s _ => by simp only [← card_filter, filter_univ_mem]
  obtain ⟨j, -, hj⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin n))) ⟨j₀, mem_univ _⟩
    (f := fun _ => b * #L) (g := fun j => n * #{s ∈ L | j ∈ s.support.image Prod.snd}) <| by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
      exact Nat.mul_le_mul_left n hsum
  exact ⟨j, hj⟩

/-- To count the live large monomials of a restricted refutation it suffices to find the
monomials of the original refutation that they come from. -/
private theorem GridRefutation.card_liveLarge_restrict_le {A : Finset (Fin m × Fin n)}
    {F ls : List (MvPolynomial (Fin m × Fin n) R)} (h : GridRefutation A F ls)
    (x : Fin m × Fin n) {c : R} (hc : c = 0 ∨ c = 1) {b : ℕ}
    (T : Finset (Fin m × Fin n →₀ ℕ))
    (hT : ∀ s ∈ liveLarge F ls b, c ^ s x ≠ 0 → s.erase x ∈ liveLarge
      (F.map (aeval (Function.update X x (C c)))) (ls.map (aeval (Function.update X x (C c)))) b →
      s ∈ T) :
    #(liveLarge (F.map (aeval (Function.update X x (C c))))
      (ls.map (aeval (Function.update X x (C c)))) b) ≤ #T := by
  classical
  refine (card_le_card fun s' hs' => ?_).trans (card_image_le (f := Finsupp.erase x))
  obtain ⟨s, hs, rfl, hcs⟩ := (h.restrict x hc).2 b s' hs'
  exact mem_image_of_mem _ (hT s hs hcs hs')

/-- Some restriction of some variable removes a share `b / (2 n)` of the live large monomials. -/
private theorem GridRefutation.exists_restrict_loses_share {A : Finset (Fin m × Fin n)}
    {F ls : List (MvPolynomial (Fin m × Fin n) R)} (h : GridRefutation A F ls) {b : ℕ}
    (hne : (liveLarge F ls b).Nonempty) (hb : b ≠ 0) :
    ∃ x ∈ A, ∃ c : R, (c = 0 ∨ c = 1) ∧
      #(liveLarge (F.map (aeval (Function.update X x (C c))))
        (ls.map (aeval (Function.update X x (C c)))) b) * (2 * n) ≤
      (2 * n - b) * #(liveLarge F ls b) := by
  classical
  set L := liveLarge F ls b
  obtain ⟨j, hj⟩ := exists_mul_card_le_mul_card_filter_hole hne hb
    fun s hs => (mem_liveLarge.1 hs).2.1
  obtain ⟨s₀, hs₀⟩ := card_pos.1 (show 0 < #{s ∈ L | j ∈ s.support.image Prod.snd} by
    nlinarith [Nat.pos_of_ne_zero hb, hne.card_pos])
  obtain ⟨x, hxs, rfl⟩ := mem_image.1 (mem_filter.1 hs₀).2
  obtain ⟨⟨p₀, hp₀, hs₀p⟩, -⟩ := mem_liveLarge.1 (mem_filter.1 hs₀).1
  have hx : x ∈ A := h.support_subset p₀ hp₀ s₀ hs₀p hxs
  refine ⟨x, hx, ?_⟩
  suffices ∃ c : R, (c = 0 ∨ c = 1) ∧ ∃ T ⊆ L, b * #L ≤ 2 * n * #T ∧
      ∀ s ∈ T, c ^ s x ≠ 0 → s.erase x ∉ liveLarge
        (F.map (aeval (Function.update X x (C c))))
        (ls.map (aeval (Function.update X x (C c)))) b by
    obtain ⟨c, hc, T, hTL, hcard, hgone⟩ := this
    refine ⟨c, hc, (Nat.mul_le_mul_right _ (h.card_liveLarge_restrict_le x hc (L \ T)
      fun s hs hcs hlive => mem_sdiff.2 ⟨hs, fun hsT => hgone s hsT hcs hlive⟩)).trans ?_⟩
    rw [Nat.sub_mul]
    exact Nat.le_sub_of_add_le (by nlinarith [card_sdiff_add_card_eq_card hTL])
  by_cases hhalf : b * #L ≤ 2 * n * #{s ∈ L | x ∈ s.support}
  · exact ⟨0, .inl rfl, _, filter_subset _ L, hhalf, fun s hs h0 _ =>
      h0 (zero_pow (Finsupp.mem_support_iff.1 (mem_filter.1 hs).2))⟩
  refine ⟨1, .inr rfl, {s ∈ L | x.2 ∈ s.support.image Prod.snd ∧ x ∉ s.support},
    filter_subset _ L, ?_, fun s hs _ hlive => ?_⟩
  · have hsplit : #{s ∈ L | x.2 ∈ s.support.image Prod.snd} ≤
        #{s ∈ L | x.2 ∈ s.support.image Prod.snd ∧ x ∉ s.support} +
          #{s ∈ L | x ∈ s.support} :=
      (card_le_card fun s hs => by grind).trans (card_union_le _ _)
    nlinarith
  obtain ⟨hsL, hjs, hxs⟩ := mem_filter.1 hs
  obtain ⟨w, hws, hwx⟩ := mem_image.1 hjs
  have hne : w ≠ x := fun h => hxs (h ▸ hws)
  obtain ⟨⟨p, hp, hsp⟩, -⟩ := mem_liveLarge.1 hsL
  refine (mem_liveLarge.1 hlive).2.2 {w}
    (singleton_subset_iff.2 ((Finsupp.support_erase (f := s)).symm ▸ mem_erase.2 ⟨hne, hws⟩))
    (List.mem_map.2 ⟨_, h.mul_mem x hx w (h.support_subset p hp s hsp hws) hne.symm (.inr hwx.symm),
      by simp [Function.update_of_ne hne]⟩)

/-- Without live large monomials, degree reduction gives a refutation. -/
private theorem GridRefutation.refutableInDegree_of_liveLarge_eq_empty
    {A : Finset (Fin m × Fin n)} {F ls : List (MvPolynomial (Fin m × Fin n) R)}
    (h : GridRefutation A F ls) {b : ℕ} (hempty : liveLarge F ls b = ∅) :
    PC.RefutableInDegree F (max b 2) := by
  classical
  refine h.isProof.exists_degree_le_of_card_support_lt_or_prod_mem (d := 2) h.one_mem
    (fun p hp s hs => or_iff_not_imp_right.2 fun hlive => ?_)
    (fun p hp v hv => by
      obtain ⟨s, hs, hvs⟩ := (mem_vars_iff_mem_support v).1 hv
      exact h.boolAxiom_mem v (h.support_subset p hp s hs hvs))
    h.totalDegree_le (by simp)
  have hholes : #(s.support.image Prod.snd) < b := not_le.1 fun hb => by
    simpa [hempty] using mem_liveLarge.2 ⟨⟨p, hp, hs⟩, hb, fun t ht htF => hlive ⟨t, ht, htF⟩⟩
  rwa [card_image_of_injOn fun v hv w hw hvw => by_contra fun hne => hlive
    ⟨{v, w}, insert_subset hv (singleton_subset_iff.2 hw),
      prod_pair (f := fun u => (X u : MvPolynomial _ R)) hne ▸
        h.mul_mem v (h.support_subset p hp s hs hv) w
          (h.support_subset p hp s hs hw) hne (.inr hvw)⟩] at hholes

/-- The induction behind the tradeoff, over the set `A` of variables of the refutation. -/
private theorem refutableInDegree_of_card_liveLarge_mul_pow_lt {b : ℕ}
    (A : Finset (Fin m × Fin n)) {F ls : List (MvPolynomial (Fin m × Fin n) R)} {k : ℕ}
    (h : GridRefutation A F ls) (hlt : #(liveLarge F ls b) * (2 * n - b) ^ k < (2 * n) ^ k) :
    PC.RefutableInDegree F (max b 2 + k) := by
  classical
  induction A using Finset.strongInduction generalizing F ls k with
  | H A ih =>
    rcases (liveLarge F ls b).eq_empty_or_nonempty with hempty | hne
    · exact (h.refutableInDegree_of_liveLarge_eq_empty hempty).mono (List.Subset.refl _)
        (Nat.le_add_right _ _)
    obtain ⟨hb, hk⟩ := ne_zero_of_mul_sub_pow_lt_pow hne.card_pos hlt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    obtain ⟨x, hx, c, hc, hshare⟩ := h.exists_restrict_loses_share hne hb
    let ρ (c : R) := aeval (R := R)
      (Function.update (X : Fin m × Fin n → MvPolynomial (Fin m × Fin n) R) x (C c))
    have step (c : R) (hc : c = 0 ∨ c = 1) (k' : ℕ)
        (h' : #(liveLarge (F.map (ρ c)) (ls.map (ρ c)) b) * (2 * n - b) ^ k' < (2 * n) ^ k') :
        PC.RefutableInDegree (F.map (ρ c)) (max b 2 + k') :=
      ih _ (erase_ssubset hx) (h.restrict x hc).1 h'
    have keep (c : R) (hc : c = 0 ∨ c = 1) :
        PC.RefutableInDegree (F.map (ρ c)) (max b 2 + (k + 1)) :=
      step c hc _ <| lt_of_le_of_lt (Nat.mul_le_mul_right _
        (h.card_liveLarge_restrict_le x hc _ fun _ hs _ _ => hs)) hlt
    have lose := step c hc k (mul_pow_lt_pow_of_mul_le hshare hlt)
    have hdeg : ∀ f ∈ F, f.totalDegree ≤ max b 2 + k := fun f hf =>
      (h.totalDegree_le f hf).trans (Nat.le_add_right_of_le (le_max_right b 2))
    rcases hc with rfl | rfl
    · exact .of_aeval_update (h.boolAxiom_mem x hx) hdeg (C_0 (R := R) ▸ lose)
        (C_1 (R := R) ▸ keep 1 (.inr rfl))
    · exact .of_aeval_update_one (h.boolAxiom_mem x hx) hdeg (C_1 (R := R) ▸ lose)
        (C_0 (R := R) ▸ keep 0 (.inl rfl))

/-- **The size–degree tradeoff of the algebraic functional pigeonhole principle** (Theorem 5.6 of
the ECCC preprint TR97-042 of [ImpagliazzoPudlakSgall1999], with explicit constants). A polynomial
calculus refutation of `algFPHP m n R` of size `S` gives one of degree at most
`2 ⌊√(2 n ln S)⌋ + 2`. -/
theorem pc_refutableInDegree_algFPHP_sqrt_log_size {ls : List (MvPolynomial (Fin m × Fin n) R)}
    (h : PC.IsProof (algFPHP m n R) ls) (h1 : 1 ∈ ls) :
    PC.RefutableInDegree (algFPHP m n R) (2 * ⌊√(2 * n * Real.log (PC.size ls))⌋₊ + 2) := by
  classical
  have hgrid : GridRefutation univ (algFPHP m n R) ls :=
    ⟨h, h1, fun _ _ _ _ => subset_univ _, fun v _ => mem_algFPHP.2 (.inr ⟨v, rfl⟩),
      fun ⟨i, j⟩ _ ⟨i', j'⟩ _ hne hline => by
        rcases hline with rfl | rfl
        · exact algPHPFunctionalityAxiom_mem_algFPHP i fun h => hne (by rw [h])
        · exact algPHP_sublist_algFPHP.subset
            (algPHPHoleAxiom_mem_algPHP (fun h => hne (by rw [h])) j),
      fun _ => totalDegree_le_two_of_mem_algFPHP⟩
  set t := ⌊√(2 * n * Real.log (PC.size ls))⌋₊ with ht
  set L := liveLarge (algFPHP m n R) ls (t + 1)
  rcases L.eq_empty_or_nonempty with hempty | ⟨s, hs⟩
  · exact (hgrid.refutableInDegree_of_liveLarge_eq_empty hempty).mono
      (List.Subset.refl _) (by omega)
  obtain ⟨⟨p, hp, hsp⟩, hholes, -⟩ := mem_liveLarge.1 hs
  have htn : t + 1 ≤ n := hholes.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))
  have h0 : (0 : Fin m × Fin n →₀ ℕ) ∈ (1 : MvPolynomial (Fin m × Fin n) R).support :=
    mem_support_iff.2 fun h10 => mem_support_iff.1 hsp
      ((subsingleton_of_zero_eq_one (by simpa using h10.symm)).elim _ _)
  have hLS : #L + 1 ≤ PC.size ls := by
    rw [← card_insert_of_notMem (show (0 : Fin m × Fin n →₀ ℕ) ∉ L from fun h => by
      simpa using (mem_liveLarge.1 h).2.1)]
    exact (card_le_card (insert_subset (mem_biUnion.2 ⟨1, List.mem_toFinset.2 h1, h0⟩)
      (filter_subset _ _))).trans (card_biUnion_le.trans
        (PC.sum_support_card_le_size _ fun _ => List.mem_toFinset.1))
  have hS : 2 ≤ PC.size ls := le_trans (Nat.succ_le_succ (card_pos.2 ⟨s, hs⟩)) hLS
  have ht1 : 1 ≤ t := Nat.le_floor <| by
    rw [Nat.cast_one, Real.one_le_sqrt]
    have := Real.log_le_log two_pos (show (2 : ℝ) ≤ PC.size ls by exact_mod_cast hS)
    have := Real.log_two_gt_d9
    cast_nlinarith [show 1 ≤ n by omega]
  refine (refutableInDegree_of_card_liveLarge_mul_pow_lt univ hgrid (k := t + 1)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hLS))
      (mul_sub_pow_lt_pow_of_mul_log_lt (by omega) ?_))).mono (List.Subset.refl _) (by omega)
  have := (Real.sqrt_lt' (by positivity)).1
    (Nat.lt_floor_add_one √(2 * n * Real.log (PC.size ls)))
  rw [← ht, sq] at this
  exact_mod_cast this

/-- **Exponential size lower bound for the algebraic functional pigeonhole principle**
(Corollary 5.7 of the ECCC preprint TR97-042 of [ImpagliazzoPudlakSgall1999], with explicit
constants). Over a nontrivial commutative ring, with `n ≥ 2` holes and any number `m` of pigeons,
every polynomial calculus refutation of `algFPHP m n R` has size at least
`exp ((n - 2) ^ 2 / (32 n))`. -/
theorem exp_sq_div_le_size_of_isProof_algFPHP [Nontrivial R]
    {ls : List (MvPolynomial (Fin m × Fin n) R)} (hn : 2 ≤ n)
    (h : PC.IsProof (algFPHP m n R) ls) (h1 : 1 ∈ ls) :
    Real.exp (((n : ℝ) - 2) ^ 2 / (32 * n)) ≤ PC.size ls := by
  have hS : 0 < PC.size ls := Nat.zero_lt_one.trans_le
    (by simpa using PC.sum_support_card_le_size (ls := ls) {1} (by simpa using h1))
  have hdeg := le_of_pc_refutableInDegree_algFPHP (by omega)
    (pc_refutableInDegree_algFPHP_sqrt_log_size h h1)
  have ht : (⌊√(2 * n * Real.log (PC.size ls))⌋₊ : ℝ) ≤ √(2 * n * Real.log (PC.size ls)) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hsq : √(2 * n * Real.log (PC.size ls)) ^ 2 = 2 * n * Real.log (PC.size ls) :=
    Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
  refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log (Nat.cast_pos.2 hS))
  rw [div_le_iff₀ (by positivity)]
  cast_nlinarith [show n ≤ 4 * ⌊√(2 * n * Real.log (PC.size ls))⌋₊ + 2 by omega]

/-- **The size of refutations of the algebraic functional pigeonhole principle is `2 ^ Ω(n)`**
(Corollary 5.7 of the ECCC preprint TR97-042 of [ImpagliazzoPudlakSgall1999]). Along any family
whose members are eventually refutations of `algFPHP (m i) (n i)` over nontrivial commutative
rings, with the number of holes tending to infinity and arbitrary numbers of pigeons,
`n = O(ln S)`. -/
theorem isBigO_natCast_log_size_of_isProof_algFPHP {ι : Type*} {l : Filter ι} {m n : ι → ℕ}
    {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, Nontrivial (R i)]
    {ls : ∀ i, List (MvPolynomial (Fin (m i) × Fin (n i)) (R i))}
    (h : ∀ᶠ i in l, PC.IsProof (algFPHP (m i) (n i) (R i)) (ls i)) (h1 : ∀ᶠ i in l, 1 ∈ ls i)
    (hn : Tendsto n l atTop) :
    (fun i => (n i : ℝ)) =O[l] fun i => Real.log (PC.size (ls i)) := by
  refine IsBigO.of_bound 128 ?_
  filter_upwards [hn.eventually_ge_atTop 4, h, h1] with i hi h h1
  have hlow := exp_sq_div_le_size_of_isProof_algFPHP (by omega) h h1
  rw [← Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hlow),
    div_le_iff₀ (by positivity)] at hlow
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
  have hsq : (n i : ℝ) ^ 2 ≤ 4 * ((n i : ℝ) - 2) ^ 2 := by cast_nlinarith
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < n i by cast_linarith)
  cast_nlinarith

end Cslib.Logic.PL.Algebraic
