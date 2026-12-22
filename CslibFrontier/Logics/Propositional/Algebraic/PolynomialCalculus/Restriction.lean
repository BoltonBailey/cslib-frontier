/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
import CslibFrontier.Foundations.Data.MvPolynomial.SubstituteOne
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.LinearCombination

/-!
# Restricting and multilinearizing polynomial calculus proofs

Two ways of lowering the degree of polynomial calculus proofs (`Cslib.Logic.PL.PC.IsProof`) in the
presence of the Boolean axioms `X i ^ 2 - X i`, as used by the size–degree tradeoff of Impagliazzo,
Pudlák and Sgall [ImpagliazzoPudlakSgall1999].

* Substituting variables or constants for the variables maps proofs to proofs
  (`Cslib.Logic.PL.PC.IsProof.map_aeval`). Conversely, refutations of the two restrictions
  `x := 0` and `x := 1` of a system containing the Boolean axiom of `x` combine into a refutation
  of the system (`Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update`): if the inputs have degree
  at most `d`, the restriction `x := 0` is refutable in degree `d` and the restriction `x := 1` in
  degree `d + 1`, then the system is refutable in degree `d + 1`. This is Lemma 5.1 of the source,
  which credits it to [CleggEdmondsImpagliazzo1996]. The same holds with the roles of the two
  restrictions exchanged (`Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update_one`).
* A derivation whose monomials involve few distinct variables can be replaced by one of low degree
  (`Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt`): if every monomial of every line
  has fewer than `b` distinct variables, and the inputs and the target have degree at most `d`,
  then the target is derivable in degree `max b d`. This is Lemma 3.1 of the source, with `b + 1`
  for its `b`. Monomials divisible by an input that is a product of distinct variables need no bound
  (`Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt_or_prod_mem`): the source removes
  such monomials before applying its Lemma 3.1, in the proof of its Theorem 5.6.
* Substituting polynomials of total degree at most one for the variables does not raise the degree
  of a refutation (`Cslib.Logic.PL.PC.RefutableInDegree.aeval_of_totalDegree_le_one`): the
  substituted inputs only have to be derivable in that degree.
* In the presence of the Boolean axioms, two polynomials of degree at most `d` that agree on the
  cube differ by a polynomial derivable in degree `d`
  (`Cslib.Logic.PL.PC.sub_mem_derivable_of_forall_eval_bitPoint`).

Theorem numbers are those of the ECCC preprint TR97-042 of the source. Its coefficients form a
field; here they form a commutative ring (a commutative semiring for the substitution of variables
or constants).

## Main results

* `Cslib.Logic.PL.PC.IsProof.map_aeval`: substitution of variables or constants.
* `Cslib.Logic.PL.PC.RefutableInDegree.aeval_of_totalDegree_le_one`: substitution of polynomials of
  degree at most one.
* `Cslib.Logic.PL.PC.sub_mem_derivable_of_forall_eval_bitPoint`: polynomials agreeing on the cube.
* `Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update`,
  `Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update_one`: combining the refutations of the two
  restrictions of a Boolean variable.
* `Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt`,
  `Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt_or_prod_mem`: degree reduction by
  multilinearization.
* `Cslib.Logic.PL.PC.refutableInDegree_of_forall_not_isBoolSolution_max`,
  `Cslib.Logic.PL.PC.refutableInDegree_max_iff`: Boolean refutation in degree
  `max D (card σ + 1)` when the inputs have degree at most `D`.

## References

* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
* [M. Clegg, J. Edmonds, R. Impagliazzo, *Using the Groebner basis algorithm to find proofs of
  unsatisfiability*][CleggEdmondsImpagliazzo1996]
-/

public section

namespace Cslib.Logic.PL.PC

open Finset MvPolynomial Cslib.Logic.PL.Algebraic
open Cslib.ForMathlib.MvPolynomial (aeval_update_X_C_monomial)

/-- Substituting a variable or a constant for every variable turns a proof from `F` into a proof
from the substituted inputs. -/
theorem IsProof.map_aeval {σ τ R : Type*} [CommSemiring R] {F ls : List (MvPolynomial σ R)}
    (h : IsProof F ls) {g : σ → MvPolynomial τ R} (hg : ∀ v, (∃ w, g v = X w) ∨ ∃ c, g v = C c) :
    IsProof (F.map (aeval g)) (ls.map (aeval g)) := by
  induction h with
  | nil => exact .nil
  | mem _ hp ih => exact ih.mem (List.mem_map_of_mem hp)
  | linear a b _ hp hq ih =>
    simpa [algebraMap_eq] using ih.linear a b (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
  | mulVar v _ hp ih =>
    exact (hg v).elim
      (fun ⟨w, hw⟩ => by simpa [hw] using ih.mulVar w (List.mem_map_of_mem hp))
      fun ⟨c, hc⟩ => by
        simpa [hc] using ih.linear c 0 (List.mem_map_of_mem hp) (List.mem_map_of_mem hp)

variable {σ R : Type*} [CommRing R] {F : List (MvPolynomial σ R)} {d : ℕ}

private theorem totalDegree_add_one_le_X_mul {v : σ} {p : MvPolynomial σ R} (hp : p ≠ 0) :
    p.totalDegree + 1 ≤ (X v * p).totalDegree := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.2 hp) Finsupp.degree
  have h : (Finsupp.single v 1 + m).degree ≤ (X v * p).totalDegree :=
    le_totalDegree (support_X_mul v p ▸ Finset.mem_map_of_mem _ hm)
  rwa [map_add, Finsupp.degree_single, add_comm, ← hmax] at h

private theorem mul_mem_derivable_of_mem {f q : MvPolynomial σ R} (hf : f ∈ F)
    (hdeg : f.totalDegree + q.totalDegree ≤ d) : q * f ∈ derivable F d :=
  mul_mem_derivable (mem_derivable_of_mem hf (by omega)) hdeg

/-! ### Substituting polynomials of degree at most one -/

/-- **Substituting polynomials of degree at most one.** If `F` is refutable in degree `d`, every
`g v` has total degree at most one, and the substitution of every input of `F` of degree at most `d`
is derivable from `G` in degree `d`, then `G` is refutable in degree `d`. -/
theorem RefutableInDegree.aeval_of_totalDegree_le_one [Nontrivial R] {τ : Type*}
    {G : List (MvPolynomial τ R)} (h : RefutableInDegree F d) {g : σ → MvPolynomial τ R}
    (hg : ∀ v, (g v).totalDegree ≤ 1)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d → aeval g f ∈ derivable G d) : RefutableInDegree G d := by
  obtain ⟨_, hls, h1, hd⟩ := h
  exact (mem_derivable.1 (by
    simpa using hls.mem_of_degree_le hd ((derivable G d).comap (aeval g).toLinearMap) hF
      (fun v p hp hpd => (eq_or_ne p 0).elim (fun h0 => by simp [h0]) fun hp0 => by
        simpa using mul_mem_derivable (show aeval g p ∈ derivable G d from hp)
          (by grind [totalDegree_add_one_le_X_mul (v := v) hp0,
            Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le hg p, hg v]))
      1 h1)).resolve_left one_ne_zero

/-- If every input of `F` is `0` or an input of `G`, a refutation of `F` of degree `d` is one of
`G`. -/
theorem RefutableInDegree.of_forall_eq_zero_or_mem [Nontrivial R] {G : List (MvPolynomial σ R)}
    (h : RefutableInDegree F d) (hF : ∀ f ∈ F, f = 0 ∨ f ∈ G) : RefutableInDegree G d :=
  h.aeval_of_totalDegree_le_one (g := X) (fun v => totalDegree_X_le v) fun f hf hd => by
    rcases hF f hf with rfl | hf2
    · simp
    · simpa [aeval_X_left_apply] using mem_derivable_of_mem hf2 hd

/-! ### Case analysis on a Boolean variable -/

section Restriction

variable [DecidableEq σ]

/-- A polynomial is the sum of its restriction to `x := 0` and a multiple of `X x` with strictly
smaller degree when nonzero. -/
private theorem exists_aeval_update_zero_add (x : σ) (p : MvPolynomial σ R) :
    ∃ r, p = aeval (Function.update X x 0) p + X x * r ∧
      (r = 0 ∨ r.totalDegree + 1 ≤ p.totalDegree) := by
  set r := ∑ m ∈ p.support with m x ≠ 0, monomial (m - Finsupp.single x 1) (p.coeff m)
  have hXr : X x * r = ∑ m ∈ p.support with m x ≠ 0, monomial m (p.coeff m) :=
    (Finset.mul_sum ..).trans <| sum_congr rfl fun m hm => by
      rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (mem_filter.1 hm).2))]
  refine ⟨r, ?_, or_iff_not_imp_left.2 fun hr => (totalDegree_add_one_le_X_mul hr).trans <|
    hXr ▸ totalDegree_finsetSum_le fun m hm =>
      (totalDegree_monomial_le ..).trans (le_totalDegree (mem_filter.1 hm).1)⟩
  nth_rw 1 2 [p.as_sum]
  rw [map_sum, hXr, Finset.sum_filter, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun m _ => by
    rw [← C_0, aeval_update_X_C_monomial]
    by_cases hm : m x = 0 <;> simp [hm, Finsupp.erase_of_notMem_support]

private theorem aeval_update_comp (x : σ) (a b : MvPolynomial σ R) (p : MvPolynomial σ R) :
    aeval (Function.update (X : σ → MvPolynomial σ R) x a)
      (aeval (Function.update (X : σ → MvPolynomial σ R) x b) p) =
      aeval (Function.update (X : σ → MvPolynomial σ R) x (aeval (Function.update X x a) b)) p :=
  DFunLike.congr_fun (f := (aeval (Function.update (X : σ → MvPolynomial σ R) x a)).comp
      (aeval (Function.update X x b))) (algHom_ext fun v => by by_cases h : v = x <;> simp [h]) p

private theorem aeval_flip_flip (x : σ) (p : MvPolynomial σ R) :
    aeval (Function.update (X : σ → MvPolynomial σ R) x (1 - X x))
      (aeval (Function.update (X : σ → MvPolynomial σ R) x (1 - X x)) p) = p := by
  simp [aeval_update_comp, aeval_X_left]

private theorem totalDegree_update_flip_le (x v : σ) :
    (Function.update (X : σ → MvPolynomial σ R) x (1 - X x) v).totalDegree ≤ 1 := by
  by_cases h : v = x <;> simp [h, totalDegree_one_sub_X_le, totalDegree_X_le]

private theorem totalDegree_flip_le (x : σ) (p : MvPolynomial σ R) :
    (aeval (Function.update (X : σ → MvPolynomial σ R) x (1 - X x)) p).totalDegree ≤
      p.totalDegree :=
  Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (totalDegree_update_flip_le x) p

/-- **Case analysis on a Boolean variable** (Lemma 5.1 of the ECCC preprint TR97-042 of
[ImpagliazzoPudlakSgall1999]). Suppose `F` contains the Boolean axiom of `x` and its inputs have
degree at most `d`. If the restriction of `F` to `x := 0` is refutable in degree `d` and the
restriction to `x := 1` in degree `d + 1`, then `F` is refutable in degree `d + 1`. -/
theorem RefutableInDegree.of_aeval_update {x : σ} (hx : boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d)
    (h₀ : RefutableInDegree (F.map (aeval (Function.update (X : σ → MvPolynomial σ R) x 0))) d)
    (h₁ : RefutableInDegree (F.map (aeval (Function.update (X : σ → MvPolynomial σ R) x 1)))
      (d + 1)) :
    RefutableInDegree F (d + 1) := by
  have h1X := totalDegree_one_sub_X_le (R := R) x
  have hlin : (1 - X x : MvPolynomial σ R) ∈ derivable F (d + 1) := by
    obtain ⟨_, hls, h1, hd⟩ := h₀
    simpa using hls.mem_of_degree_le hd
      ((derivable F (d + 1)).comap (LinearMap.mulLeft R (1 - X x)))
      (fun _ hf _ =>
        let ⟨g, hg, hgf⟩ := List.mem_map.1 hf
        let ⟨r, hr, hrd⟩ := exists_aeval_update_zero_add x g
        hgf ▸ show (1 - X x) * aeval (Function.update X x 0) g ∈ derivable F (d + 1) from
          (show (1 - X x) * aeval (Function.update X x 0) g = (1 - X x) * g + r * boolAxiom x by
            rw [boolAxiom]
            linear_combination (X x - 1 : MvPolynomial σ R) * hr) ▸
            add_mem (mul_mem_derivable_of_mem hg (by grind [hF g hg]))
              (hrd.elim (fun h => by simp [h]) fun h => mul_mem_derivable_of_mem hx
                (by grind [hF g hg, totalDegree_boolAxiom_le (R := R) x])))
      (fun v q hq _ => by
        simpa [mul_left_comm] using X_mul_mem_derivable (show (1 - X x) * q ∈ _ from hq)
          (mul_left_comm (1 - X x) (X v) q ▸ by total_degree)) 1 h1
  obtain ⟨_, hls, h1, hd⟩ := h₁
  exact exists_isProof_of_mem_derivable hx ((hF _ hx).trans d.le_succ) <|
    hls.mem_of_degree_le hd (derivable F (d + 1)) (fun _ hf _ =>
      let ⟨g, hg, hgf⟩ := List.mem_map.1 hf
      let flip : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := aeval (Function.update X x (1 - X x))
      let ⟨r, hr, hrd⟩ := exists_aeval_update_zero_add x (flip g)
      hgf ▸ (show aeval (Function.update X x 1) g = g - flip r * (1 - X x) by
        have h0 : g = aeval (Function.update X x 1) g + (1 - X x) * flip r := by
          simpa [flip, aeval_update_comp] using (aeval_flip_flip x g).symm.trans (congrArg flip hr)
        linear_combination -h0) ▸
        sub_mem (mem_derivable_of_mem hg ((hF g hg).trans d.le_succ))
          (mul_mem_derivable hlin (hrd.elim
            (fun h => by simpa [h] using h1X.trans (Nat.le_add_left 1 d))
            fun h => (Nat.add_le_add h1X (totalDegree_flip_le x r)).trans
              ((Nat.add_comm 1 _ ▸ h).trans (((totalDegree_flip_le x g).trans (hF g hg)).trans
                d.le_succ)))))
      (fun _ _ => X_mul_mem_derivable) 1 h1

/-- **Case analysis on a Boolean variable, roles exchanged**: the variant of Lemma 5.1 of the ECCC
preprint TR97-042 of [ImpagliazzoPudlakSgall1999] that the proof of its Theorem 5.6 also uses.
Suppose `F` contains the Boolean axiom of `x` and its inputs have degree at most `d`. If the
restriction of `F` to `x := 1` is refutable in degree `d` and the restriction to `x := 0` in degree
`d + 1`, then `F` is refutable in degree `d + 1`. -/
theorem RefutableInDegree.of_aeval_update_one {x : σ} (hx : boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d)
    (h₁ : RefutableInDegree (F.map (aeval (Function.update (X : σ → MvPolynomial σ R) x 1))) d)
    (h₀ : RefutableInDegree (F.map (aeval (Function.update (X : σ → MvPolynomial σ R) x 0)))
      (d + 1)) :
    RefutableInDegree F (d + 1) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨[boolAxiom x], .mem .nil hx,
      Subsingleton.elim (1 : MvPolynomial σ R) (boolAxiom x) ▸ List.mem_singleton_self _,
      by simp [(hF _ hx).trans d.le_succ]⟩
  set flip : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := aeval (Function.update X x (1 - X x))
  exact RefutableInDegree.aeval_of_totalDegree_le_one (RefutableInDegree.of_aeval_update
    (List.mem_map.2 ⟨boolAxiom x, hx, by
      simp only [boolAxiom, map_sub, map_pow, aeval_X, Function.update_self]
      ring⟩)
    (fun _ hf => let ⟨g, hg, hgf⟩ := List.mem_map.1 hf
      hgf ▸ (totalDegree_flip_le x g).trans (hF g hg))
    (by simpa [List.map_map, Function.comp_def, flip, aeval_update_comp] using h₁)
    (by simpa [List.map_map, Function.comp_def, flip, aeval_update_comp] using h₀))
    (totalDegree_update_flip_le x) fun _ hf _ =>
      let ⟨g, hg, hgf⟩ := List.mem_map.1 hf
      hgf ▸ (aeval_flip_flip x g).symm ▸ mem_derivable_of_mem hg ((hF g hg).trans d.le_succ)

end Restriction

/-! ### Multilinearization -/

/-- Replace every positive exponent in a monomial by `1`. -/
private noncomputable def cap (m : σ →₀ ℕ) : σ →₀ ℕ :=
  m.mapRange (min · 1) (Nat.zero_min 1)

private theorem cap_apply (m : σ →₀ ℕ) (i : σ) : cap m i = min (m i) 1 :=
  Finsupp.mapRange_apply

private theorem support_cap (m : σ →₀ ℕ) : (cap m).support = m.support :=
  Finset.ext fun _ => by grind [cap_apply]

private theorem degree_cap (m : σ →₀ ℕ) : (cap m).degree = #m.support := by
  rw [Finsupp.degree_apply, support_cap, card_eq_sum_ones]
  exact sum_congr rfl fun _ hi =>
    Nat.min_eq_right (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))

private theorem support_single_add_cap (v : σ) (m : σ →₀ ℕ) :
    (Finsupp.single v 1 + cap m).support = (Finsupp.single v 1 + m).support :=
  Finset.ext fun _ => by grind [cap_apply]

/-- Some squarefree monomial that is an input divides the monomial. -/
private def DivisibleByInput (F : List (MvPolynomial σ R)) (m : σ →₀ ℕ) : Prop :=
  ∃ t ⊆ m.support, ∏ x ∈ t, X x ∈ F

open Classical in
/-- Remove the monomials divisible by a squarefree monomial input and replace every positive
exponent in the others by `1`, as a linear map. -/
private noncomputable def reduce (F : List (MvPolynomial σ R)) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (basisMonomials σ R).constr R fun m =>
    if DivisibleByInput F m then 0 else monomial (cap m) 1

open Classical in
private theorem reduce_monomial (m : σ →₀ ℕ) (a : R) :
    reduce F (monomial m a) =
      if DivisibleByInput F m then 0 else monomial (cap m) a := by
  rw [show monomial m a = a • basisMonomials σ R m by simp [smul_monomial],
    map_smul, reduce, Module.Basis.constr_basis]
  split_ifs <;> simp [smul_monomial]

private theorem monomial_sub_mapRange_mem {m : σ →₀ ℕ} (hbool : ∀ x ∈ m.support, boolAxiom x ∈ F)
    (hm : m.degree ≤ d) :
    monomial m (1 : R) - monomial (cap m) 1 ∈ derivable F d := by
  classical
  induction hn : m.degree using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    by_cases h2 : ∀ x, m x ≤ 1
    · simp [show cap m = m from Finsupp.ext fun i => Nat.min_eq_left (h2 i)]
    obtain ⟨x, hx⟩ := not_forall.1 h2
    obtain ⟨k, rfl⟩ : ∃ k, m = k + Finsupp.single x 2 :=
      ⟨m - Finsupp.single x 2, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))).symm⟩
    have hdeg (c : ℕ) : (k + Finsupp.single x c).degree = k.degree + c := by
      rw [map_add, Finsupp.degree_single]
    rw [← sub_add_sub_cancel (G := MvPolynomial σ R) _ (monomial (k + Finsupp.single x 1) 1),
      ← show cap (k + Finsupp.single x 1) = cap (k + Finsupp.single x 2) from
        Finsupp.ext fun _ => by grind [cap_apply]]
    exact add_mem
      ((show monomial k (1 : R) * boolAxiom x = _ by
        rw [boolAxiom, mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial,
          mul_one]) ▸
        mul_mem_derivable_of_mem (hbool x (Finsupp.mem_support_iff.2 (by simp)))
          ((Nat.add_le_add (totalDegree_boolAxiom_le x) (totalDegree_monomial_le ..)).trans
            (Nat.add_comm 2 _ ▸ hdeg 2 ▸ hm)))
      (ih _ (by grind [hdeg 1, hdeg 2])
        (fun y hy => hbool y (Finsupp.support_mono (fun _ => by grind) hy))
        (by grind [hdeg 1, hdeg 2]) rfl)

/-- A monomial divisible by a squarefree monomial input is derivable in its degree. -/
private theorem monomial_mem_of_divisibleByInput {m : σ →₀ ℕ} (h : DivisibleByInput F m)
    (hm : m.degree ≤ d) : monomial m (1 : R) ∈ derivable F d := by
  classical
  obtain ⟨t, ht, hF⟩ := h
  set u : σ →₀ ℕ := ∑ x ∈ t, Finsupp.single x 1
  have hprod : (∏ x ∈ t, X x : MvPolynomial σ R) = monomial u 1 :=
    (monomial_sum_one t fun x => Finsupp.single x 1).symm
  have hle : u ≤ m := fun y => by
    simpa only [u, sum_apply, Finsupp.single_apply, sum_ite_eq] using (em (y ∈ t)).elim
      (fun hy => by simp [hy, Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (ht hy))])
      fun hy => by simp [hy]
  exact (show monomial m (1 : R) = monomial (m - u) 1 * ∏ x ∈ t, X x by
    rw [hprod, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hle]) ▸
    mul_mem_derivable_of_mem hF ((Nat.add_le_add (hprod ▸ totalDegree_monomial_le ..)
      (totalDegree_monomial_le ..)).trans <| show u.degree + (m - u).degree ≤ d from
        map_add Finsupp.degree u (m - u) ▸ (add_tsub_cancel_of_le hle).symm ▸ hm)

private theorem sub_reduce_mem {p : MvPolynomial σ R}
    (hbool : ∀ x ∈ p.vars, boolAxiom x ∈ F) (hp : p.totalDegree ≤ d) :
    p - reduce F p ∈ derivable F d := by
  classical
  rw [show p - reduce F p = ∑ m ∈ p.support, p.coeff m • (monomial m 1 - reduce F (monomial m 1)) by
    nth_rw 1 2 [p.as_sum]
    simp only [map_sum, ← sum_sub_distrib, smul_sub, ← map_smul, smul_eq_mul, mul_one]]
  exact Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ <|
    (reduce_monomial m (1 : R)).symm ▸ (em (DivisibleByInput F m)).elim
      (fun h => by
        simpa [h] using monomial_mem_of_divisibleByInput h ((le_totalDegree hm).trans hp))
      fun h => by
        simpa [h] using monomial_sub_mapRange_mem
          (fun x hx => hbool x ((mem_vars_iff_mem_support x).2 ⟨m, hm, hx⟩))
          ((le_totalDegree hm).trans hp)

/-- **Polynomials agreeing on the cube.** Suppose `F` contains the Boolean axiom of every variable.
If `p` and `q` have total degree at most `d` and agree at every point of the cube, then `p - q` is
derivable from `F` in degree `d`. -/
theorem sub_mem_derivable_of_forall_eval_bitPoint (hbool : ∀ v, boolAxiom v ∈ F)
    {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : ∀ x : σ → Bool, eval (BitString.bitPoint x) p = eval (BitString.bitPoint x) q) :
    p - q ∈ derivable F d := by
  classical
  set r := ∑ m ∈ (p - q).support, monomial (cap m) ((p - q).coeff m)
  have hr0 : r = 0 := BitString.eq_zero_of_mem_restrictDegree_of_forall_eval_bitPoint
    (Submodule.sum_mem _ fun m _ => (mem_restrictDegree _ _ _).2 fun _ hs i =>
      mem_singleton.1 (support_monomial_subset hs) ▸ cap_apply m i ▸ min_le_right _ _)
    fun x => by
      rw [show (0 : R) = eval (BitString.bitPoint x) (p - q) by simp [h x], (p - q).as_sum,
        map_sum, map_sum]
      exact sum_congr rfl fun m _ => by
        simp only [eval_monomial, Finsupp.prod, support_cap, cap_apply, BitString.bitPoint]
        exact congrArg _ (prod_congr rfl fun i hi => by
          rw [BitString.bitVal_pow _ (by grind [Finsupp.mem_support_iff.1 hi]),
            BitString.bitVal_pow _ (Finsupp.mem_support_iff.1 hi)])
  exact (show p - q =
      ∑ m ∈ (p - q).support, (p - q).coeff m • (monomial m 1 - monomial (cap m) 1) by
    conv_lhs => rw [← sub_zero (p - q), ← hr0, (p - q).as_sum]
    simp only [r, ← sum_sub_distrib, smul_sub, smul_monomial, smul_eq_mul, mul_one]).symm ▸
    Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ <|
      monomial_sub_mapRange_mem (fun v _ => hbool v) ((le_totalDegree hm).trans (by total_degree))

private theorem reduce_X_mul (v : σ) (p : MvPolynomial σ R) :
    reduce F (X v * reduce F p) = reduce F (X v * p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [reduce_monomial, X, monomial_mul_monomial, one_mul]
    split_ifs with h
    · rw [mul_zero, map_zero, reduce_monomial, ite_eq_left
        (show DivisibleByInput F (Finsupp.single v 1 + m) from
          h.imp fun _ ht => ⟨ht.1.trans (Finsupp.support_mono le_add_self), ht.2⟩)]
    · rw [monomial_mul_monomial, one_mul, reduce_monomial, reduce_monomial,
        show cap (Finsupp.single v 1 + cap m) = cap (Finsupp.single v 1 + m) from
          Finsupp.ext fun _ => by grind [cap_apply]]
      exact if_congr (by simp only [DivisibleByInput, support_single_add_cap]) rfl rfl
  | add _ _ hp hq => simp only [map_add, mul_add, hp, hq]

private theorem exists_of_mem_support_X_mul_reduce {v : σ} {p : MvPolynomial σ R} {m : σ →₀ ℕ}
    (hm : m ∈ (X v * reduce F p).support) :
    ∃ n ∈ p.support, ¬ DivisibleByInput F n ∧ m = Finsupp.single v 1 + cap n := by
  classical
  obtain ⟨n', hn', rfl⟩ := mem_map.1 (support_X_mul v (reduce F p) ▸ hm)
  obtain ⟨n, hn, h⟩ := mem_biUnion.1 (support_sum (map_sum (reduce F) _ _ ▸ p.as_sum ▸ hn'))
  rw [reduce_monomial] at h
  exact (em (DivisibleByInput F n)).elim (fun hd => by simp [hd] at h)
    fun hd => ⟨n, hn, hd, (by simpa [hd] using h : n' = cap n ∧ _).1 ▸ rfl⟩

/-- **Degree reduction modulo monomial inputs.** Suppose every monomial of every line of a proof
from `F` has fewer than `b` distinct variables or is divisible by a product `∏ x ∈ t, X x` of
distinct variables that is an input, `F` contains the Boolean axiom of every variable occurring in
a line, and the inputs and a line `g` have degree at most `d`. Then `g` has a derivation from `F`
of degree at most `max b d`. The proof of Theorem 5.6 of the ECCC preprint TR97-042 of
[ImpagliazzoPudlakSgall1999] removes the monomials divisible by a monomial input and applies
Lemma 3.1 to the rest. -/
theorem IsProof.exists_degree_le_of_card_support_lt_or_prod_mem {ls : List (MvPolynomial σ R)}
    {g : MvPolynomial σ R} {b : ℕ} (h : IsProof F ls) (hg : g ∈ ls)
    (hb : ∀ p ∈ ls, ∀ m ∈ p.support, #m.support < b ∨ ∃ t ⊆ m.support, ∏ x ∈ t, X x ∈ F)
    (hbool : ∀ p ∈ ls, ∀ x ∈ p.vars, boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d) (hgd : g.totalDegree ≤ d) :
    ∃ ms, IsProof F ms ∧ g ∈ ms ∧ degree ms ≤ max b d := by
  classical
  have key : ∀ p ∈ ls, reduce F p ∈ derivable F (max b d) ∧ ∃ f, f ∈ F := by
    clear hg
    induction h with
    | nil => simp
    | mem _ hp ih =>
      have hpd := (hF _ hp).trans (le_max_right b d)
      exact List.forall_mem_cons.2 ⟨⟨by
          simpa using sub_mem (mem_derivable_of_mem hp hpd)
            (sub_reduce_mem (hbool _ List.mem_cons_self) hpd), _, hp⟩,
        ih (List.forall_mem_cons.1 hb).2 (List.forall_mem_cons.1 hbool).2⟩
    | linear a c _ hp hq ih =>
      have ih := ih (List.forall_mem_cons.1 hb).2 (List.forall_mem_cons.1 hbool).2
      exact List.forall_mem_cons.2 ⟨⟨by
          simpa only [C_mul', map_add, map_smul] using
            add_mem (Submodule.smul_mem _ _ (ih _ hp).1) (Submodule.smul_mem _ _ (ih _ hq).1),
        (ih _ hp).2⟩, ih⟩
    | @mulVar ls p v _ hp ih =>
      have ih := ih (List.forall_mem_cons.1 hb).2 (List.forall_mem_cons.1 hbool).2
      have hdeg : (X v * reduce F p).totalDegree ≤ b := Finset.sup_le fun _ hm =>
        let ⟨n, hn, hnd, hm'⟩ := exists_of_mem_support_X_mul_reduce hm
        hm' ▸ show (Finsupp.single v 1 + cap n : σ →₀ ℕ).degree ≤ b by
          simpa only [map_add, Finsupp.degree_single, degree_cap, Nat.add_comm] using
            Nat.succ_le_of_lt ((hb p (List.mem_cons_of_mem _ hp) n hn).resolve_right hnd)
      exact List.forall_mem_cons.2 ⟨⟨reduce_X_mul v p ▸ by
        simpa using sub_mem (X_mul_mem_derivable (ih p hp).1 (hdeg.trans (le_max_left b d)))
          (sub_reduce_mem (fun x hx => let ⟨_, hm, hxm⟩ := (mem_vars_iff_mem_support x).1 hx
            let ⟨n, hn, _, hm'⟩ := exists_of_mem_support_X_mul_reduce hm
            hbool _ List.mem_cons_self x ((mem_vars_iff_mem_support x).2 ⟨_,
              support_X_mul v p ▸ mem_map_of_mem _ hn, support_single_add_cap v n ▸ hm' ▸ hxm⟩))
            (hdeg.trans (le_max_left b d))), (ih p hp).2⟩, ih⟩
  obtain ⟨hred, f, hf⟩ := key g hg
  exact exists_isProof_of_mem_derivable hf ((hF f hf).trans (le_max_right b d))
    (by simpa using add_mem hred (sub_reduce_mem (hbool g hg) (hgd.trans (le_max_right b d))))

/-- **Degree reduction** (Lemma 3.1 of the ECCC preprint TR97-042 of
[ImpagliazzoPudlakSgall1999], with `b + 1` for its `b`). Suppose every monomial of every line of a
proof from `F` has fewer than `b` distinct variables, `F` contains the Boolean axiom of every
variable occurring in a line, and the inputs and a line `g` have degree at most `d`. Then `g` has a
derivation from `F` of degree at most `max b d`. -/
theorem IsProof.exists_degree_le_of_card_support_lt {ls : List (MvPolynomial σ R)}
    {g : MvPolynomial σ R} {b : ℕ} (h : IsProof F ls) (hg : g ∈ ls)
    (hb : ∀ p ∈ ls, ∀ m ∈ p.support, #m.support < b)
    (hbool : ∀ p ∈ ls, ∀ x ∈ p.vars, boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d) (hgd : g.totalDegree ≤ d) :
    ∃ ms, IsProof F ms ∧ g ∈ ms ∧ degree ms ≤ max b d :=
  h.exists_degree_le_of_card_support_lt_or_prod_mem hg
    (fun p hp m hm => .inl (hb p hp m hm)) hbool hF hgd

/-- The refutation case of the all-variable bound in Lemma 3.1 of ECCC preprint TR97-042
[ImpagliazzoPudlakSgall1999]. A Boolean-unsatisfiable list `F` of degree-at-most-`D` polynomials
over a field has a polynomial calculus refutation of degree at most `max D (card σ + 1)`
from `F` and the Boolean axioms. -/
theorem refutableInDegree_of_forall_not_isBoolSolution_max {σ K : Type*} [Fintype σ] [Field K]
    {F : List (MvPolynomial σ K)} {D : ℕ} (hF : ∀ f ∈ F, f.totalDegree ≤ D)
    (h : ∀ x, ¬ IsBoolSolution F x) :
    RefutableInDegree (F ++ boolAxioms σ K) (max D (Fintype.card σ + 1)) := by
  classical
  obtain ⟨_, hls, h1, -⟩ :=
    RefutableInDegree.of_ns (NS.refutableInDegree_of_forall_not_isBoolSolution hF h)
  obtain ⟨ms, hms, h1m, hdm⟩ := hls.exists_degree_le_of_card_support_lt
    (b := Fintype.card σ + 1) (d := max D (Fintype.card σ + 1)) h1
    (fun _ _ m _ => Nat.lt_succ_of_le (Finset.card_le_univ m.support))
    (fun _ _ i _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms i))
    (fun f hf => (List.mem_append.1 hf).elim (fun hf => (hF f hf).trans (le_max_left _ _))
      fun hf => let ⟨i, hi⟩ := mem_boolAxioms.1 hf
        hi ▸ by total_degree [boolAxiom, Fintype.card_pos_iff.2 ⟨i⟩]) (by simp)
  exact ⟨ms, hms, h1m, hdm.trans (max_le (le_max_right _ _) le_rfl)⟩

/-- Inputs of degree at most `D`, together with the Boolean axioms, have a polynomial calculus
refutation in degree at most `max D (card σ + 1)` exactly when they have no Boolean solution. -/
theorem refutableInDegree_max_iff {σ K : Type*} [Fintype σ] [Field K]
    {F : List (MvPolynomial σ K)} {D : ℕ} (hF : ∀ f ∈ F, f.totalDegree ≤ D) :
    RefutableInDegree (F ++ boolAxioms σ K) (max D (Fintype.card σ + 1)) ↔
      ∀ x, ¬ IsBoolSolution F x :=
  ⟨fun h x => h.not_isBoolSolution x, refutableInDegree_of_forall_not_isBoolSolution_max hF⟩

end Cslib.Logic.PL.PC
