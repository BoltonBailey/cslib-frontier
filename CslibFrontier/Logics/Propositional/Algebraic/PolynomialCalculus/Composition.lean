/-
Copyright (c) 2026 Vincent Palma, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof

/-!
# Composing polynomial calculus proofs

`PC.IsProof.comp` continues a proof with a derivation whose inputs already occur among its
lines. More generally, `PC.IsProof.comp_of_mem` allows the continuation to use target axioms
directly. Only source axioms that actually occur in the continuation need a justification.
`PC.IsProof.exists_simulation` derives the missing axioms once, then replays the source lines
with simultaneous bounds on size and degree.

`PC.IsProof.exists_prod_mul` applies the existing bounded monomial-multiplication construction
to a line of a proof, preserving all its old lines and bounding the additional monomial count.
These are the proof-composition operations used by the resolution-to-PCR simulation.

## Main results

* `Cslib.Logic.PL.PC.degree_append`: degree of concatenated proof lists.
* `Cslib.Logic.PL.PC.IsProof.comp`: substitute already proved inputs into a derivation.
* `Cslib.Logic.PL.PC.IsProof.exists_simulation`: replay a derivation with bounded proofs of
  the missing inputs.
* `Cslib.Logic.PL.PC.IsProof.exists_prod_mul`: extend a proof by a product of variables.
-/

public section

namespace Cslib.Logic.PL.PC

open MvPolynomial

variable {V R : Type*} [CommSemiring R]

/-- The degree of concatenated proof lists is the larger of their degrees. -/
@[simp] theorem degree_append (ls ls' : List (MvPolynomial V R)) :
    degree (ls ++ ls') = max (degree ls) (degree ls') := by
  induction ls with
  | nil => simp
  | cons p ls ih => simp [ih, max_assoc]

/-- The support sizes of any set of distinct proof lines sum to at most the size of the proof. -/
theorem sum_support_card_le_size {ls : List (MvPolynomial V R)} (t : Finset (MvPolynomial V R))
    (ht : ∀ p ∈ t, p ∈ ls) : (∑ p ∈ t, p.support.card) ≤ size ls := by
  classical
  refine (Finset.sum_le_sum_of_subset (t := ls.toFinset)
    (fun p hp => List.mem_toFinset.2 (ht p hp))).trans ?_
  clear ht
  induction ls with
  | nil => simp
  | cons p ls ih =>
    rw [List.toFinset_cons, size_cons]
    by_cases hp : p ∈ ls.toFinset
    · rw [Finset.insert_eq_of_mem hp]
      omega
    · rw [Finset.sum_insert hp]
      omega

/-- Replay a derivation above a proof from `F`. Each source axiom occurring as a line may
either belong to `F` or already occur in the proof below it. -/
theorem IsProof.comp_of_mem {F G ls ls' : List (MvPolynomial V R)}
    (h : IsProof F ls) (h' : IsProof G ls')
    (hG : ∀ p ∈ G, p ∈ ls' → p ∈ F ∨ p ∈ ls) : IsProof F (ls' ++ ls) := by
  induction h' with
  | nil => exact h
  | @mem ms p _ hp ih =>
    have hms := ih fun q hq hm => hG q hq (List.mem_cons_of_mem _ hm)
    rcases hG p hp List.mem_cons_self with hf | hmem
    · exact hms.mem hf
    · have hm := List.mem_append_right ms hmem
      simpa using hms.linear 1 0 hm hm
  | linear a b _ hp hq ih =>
    exact (ih fun q hq hm => hG q hq (List.mem_cons_of_mem _ hm)).linear a b
      (List.mem_append_left _ hp) (List.mem_append_left _ hq)
  | mulVar v _ hp ih =>
    exact (ih fun q hq hm => hG q hq (List.mem_cons_of_mem _ hm)).mulVar v
      (List.mem_append_left _ hp)

/-- Continue a proof with a derivation whose inputs already occur in it. Its old lines remain
as a shared suffix, and its length and size are exactly those of the concatenation. -/
theorem IsProof.comp {F G ls ls' : List (MvPolynomial V R)}
    (h : IsProof F ls) (h' : IsProof G ls') (hG : G ⊆ ls) : IsProof F (ls' ++ ls) :=
  h.comp_of_mem h' fun _ hp _ => Or.inr (hG hp)

/-- At every point, some input occurring as a line of a refutation has nonzero value. -/
theorem IsProof.exists_mem_input_eval_ne_zero [Nontrivial R] {F ls : List (MvPolynomial V R)}
    (h : IsProof F ls) (h1 : 1 ∈ ls) (x : V → R) :
    ∃ p ∈ F, p ∈ ls ∧ eval x p ≠ 0 := by
  classical
  let G := F.filter fun p => decide (p ∈ ls)
  have hu : IsProof G (ls ++ []) :=
    IsProof.nil.comp_of_mem h fun p hf hp => .inl (List.mem_filter.2 ⟨hf, by simp [hp]⟩)
  obtain ⟨p, hp, hne⟩ := hu.exists_eval_ne_zero (by simpa using h1) x
  obtain ⟨hf, hmem⟩ := List.mem_filter.1 hp
  exact ⟨p, hf, of_decide_eq_true hmem, hne⟩

/-- Suppose every used input missing from `G` has a derivation of degree at most `d` and
size at most `b` times its own support size. A proof from `G` then replays every line of
the original proof above a shared suffix of size at most `b * size ls` and degree at most `d`.
Repeated inputs can reuse their first derivation. -/
theorem IsProof.exists_simulation {F G ls : List (MvPolynomial V R)} {b d : ℕ}
    (h : IsProof F ls)
    (hinput : ∀ p ∈ F, p ∈ ls → p ∉ G → ∃ qs, IsProof G qs ∧ p ∈ qs ∧
      size qs ≤ b * p.support.card ∧ degree qs ≤ d) :
    ∃ qs, IsProof G (ls ++ qs) ∧ size qs ≤ b * size ls ∧ degree qs ≤ d := by
  classical
  suffices ∃ qs, IsProof G qs ∧ (∀ p ∈ F, p ∈ ls → p ∈ G ∨ p ∈ qs) ∧
      size qs ≤ b * size ls ∧ degree qs ≤ d by
    obtain ⟨qs, hqs, hmem, hs, hd⟩ := this
    exact ⟨qs, hqs.comp_of_mem h hmem, hs, hd⟩
  clear h
  induction ls with
  | nil => exact ⟨[], .nil, by simp, by simp, by simp⟩
  | cons p ls ih =>
    obtain ⟨qs, hqs, hmem, hs, hd⟩ :=
      ih fun q hf hm => hinput q hf (List.mem_cons_of_mem _ hm)
    by_cases hnew : p ∈ F ∧ p ∉ G ∧ p ∉ qs
    · obtain ⟨ps, hps, hp, hsize, hdegree⟩ := hinput p hnew.1 List.mem_cons_self hnew.2.1
      refine ⟨ps ++ qs, hps.append hqs, ?_, ?_, by simpa using max_le hdegree hd⟩
      · intro q hf hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact .inr (List.mem_append_left _ hp)
        · exact (hmem q hf hm).imp_right (List.mem_append_right ps)
      · simpa only [size_append, size_cons, Nat.mul_add] using Nat.add_le_add hsize hs
    · refine ⟨qs, hqs, ?_, hs.trans ?_, hd⟩
      · intro q hf hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact or_iff_not_imp_left.2 fun hg => by_contra fun hq => hnew ⟨hf, hg, hq⟩
        · exact hmem q hf hm
      · exact Nat.mul_le_mul_left b (Nat.le_add_left _ _)

/-- Multiply an already proved line by the variables indexed by a finite set, preserving all
old lines. The extension adds at most `(#s + 1) * p.support.card` monomials: it repeats `p`
once and then multiplies by one variable at a time. Repeated variables in `v` are allowed. -/
theorem IsProof.exists_prod_mul {F ls : List (MvPolynomial V R)} {p : MvPolynomial V R}
    (h : IsProof F ls) (hp : p ∈ ls) {ι : Type*} (s : Finset ι) (v : ι → V) :
    ∃ ms, IsProof F ms ∧ ls ⊆ ms ∧ (∏ i ∈ s, X (v i)) * p ∈ ms ∧
      size ms ≤ size ls + (s.card + 1) * p.support.card ∧
      degree ms ≤ max (degree ls) (p.totalDegree + s.card) := by
  classical
  let m : V →₀ ℕ := ∑ i ∈ s, Finsupp.single (v i) 1
  have hm : m.degree = s.card := by simp [m]
  obtain ⟨ns, hns, hn, hs, hd⟩ :=
    exists_isProof_monomial_mul (F := [p]) (List.mem_singleton_self p) m
  have hprod : (monomial m (1 : R)) = ∏ i ∈ s, X (v i) := by
    rw [show m = ∑ i ∈ s, Finsupp.single (v i) 1 from rfl, monomial_sum_one]; rfl
  refine ⟨ns ++ ls, h.comp hns (by simpa using hp), List.subset_append_right _ _,
    hprod ▸ List.mem_append_left _ hn, ?_, ?_⟩
  · rw [hm] at hs
    rw [size_append]; omega
  · rw [degree_append]
    exact max_le ((hm ▸ hd).trans (le_max_right _ _)) (le_max_left _ _)

end Cslib.Logic.PL.PC
