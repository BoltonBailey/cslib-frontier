/-
Copyright (c) 2026 Vincent Palma, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Invariant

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

`PC.derivable` packages the polynomials derivable from `F` in degree at most `d` (together with
`0`) as an `R`-submodule closed under bounded multiplication (`PC.X_mul_mem_derivable`,
`PC.mul_mem_derivable`).

## Main results

* `Cslib.Logic.PL.PC.degree_append`: degree of concatenated proof lists.
* `Cslib.Logic.PL.PC.IsProof.comp`: substitute already proved inputs into a derivation.
* `Cslib.Logic.PL.PC.IsProof.exists_simulation`: replay a derivation with bounded proofs of
  the missing inputs.
* `Cslib.Logic.PL.PC.IsProof.exists_prod_mul`: extend a proof by a product of variables.
* `Cslib.Logic.PL.PC.derivable`: submodule of polynomials derivable in degree at most `d`.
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
  refine (Finset.sum_le_sum_of_subset fun _ hp => List.mem_toFinset.2 (ht _ hp)).trans ?_
  rw [← List.toFinset_dedup, List.sum_toFinset _ ls.nodup_dedup]
  exact (ls.dedup_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- Replay a derivation above a proof from `F`. Each source axiom occurring as a line may
either belong to `F` or already occur in the proof below it. -/
theorem IsProof.comp_of_mem {F G ls ls' : List (MvPolynomial V R)}
    (h : IsProof F ls) (h' : IsProof G ls')
    (hG : ∀ p ∈ G, p ∈ ls' → p ∈ F ∨ p ∈ ls) : IsProof F (ls' ++ ls) := by
  induction h' with
  | nil => exact h
  | @mem ms p _ hp ih =>
    have hms := ih fun _ hq hm => hG _ hq (.tail _ hm)
    exact (hG p hp (.head _)).elim hms.mem fun hm => by
      simpa using hms.linear 1 0 (List.mem_append_right ms hm) (List.mem_append_right ms hm)
  | linear a b _ hp hq ih =>
    exact (ih fun _ hq hm => hG _ hq (.tail _ hm)).linear a b
      (List.mem_append_left _ hp) (List.mem_append_left _ hq)
  | mulVar v _ hp ih =>
    exact (ih fun _ hq hm => hG _ hq (.tail _ hm)).mulVar v (List.mem_append_left _ hp)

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
  exact ((IsProof.nil.comp_of_mem (F := F.filter (decide <| · ∈ ls)) h fun _ hf hp =>
    .inl (List.mem_filter.2 ⟨hf, by simp [hp]⟩)).exists_eval_ne_zero (by simpa using h1) x).imp
    fun _ ⟨hp, hne⟩ => ⟨(List.mem_filter.1 hp).1, of_decide_eq_true (List.mem_filter.1 hp).2, hne⟩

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
      size qs ≤ b * size ls ∧ degree qs ≤ d from
    this.imp fun _ ⟨hqs, hmem, hs, hd⟩ => ⟨hqs.comp_of_mem h hmem, hs, hd⟩
  clear h
  induction ls with
  | nil => exact ⟨[], .nil, by simp, by simp, by simp⟩
  | cons p ls ih =>
    obtain ⟨qs, hqs, hmem, hs, hd⟩ := ih fun q hf hm => hinput q hf (.tail _ hm)
    by_cases hnew : p ∈ F ∧ p ∉ G ∧ p ∉ qs
    · obtain ⟨ps, hps, hp, hsize, hdegree⟩ := hinput p hnew.1 List.mem_cons_self hnew.2.1
      exact ⟨ps ++ qs, hps.append hqs, fun _ _ _ => by grind,
        by simpa only [size_append, size_cons, Nat.mul_add] using Nat.add_le_add hsize hs,
        by simpa using max_le hdegree hd⟩
    · exact ⟨qs, hqs, fun _ _ _ => by grind,
        hs.trans (Nat.mul_le_mul_left b (Nat.le_add_left _ _)), hd⟩

/-- Multiply an already proved line by the variables indexed by a finite set, preserving all
old lines. The extension adds at most `(#s + 1) * p.support.card` monomials: it repeats `p`
once and then multiplies by one variable at a time. Repeated variables in `v` are allowed. -/
theorem IsProof.exists_prod_mul {F ls : List (MvPolynomial V R)} {p : MvPolynomial V R}
    (h : IsProof F ls) (hp : p ∈ ls) {ι : Type*} (s : Finset ι) (v : ι → V) :
    ∃ ms, IsProof F ms ∧ ls ⊆ ms ∧ (∏ i ∈ s, X (v i)) * p ∈ ms ∧
      size ms ≤ size ls + (s.card + 1) * p.support.card ∧
      degree ms ≤ max (degree ls) (p.totalDegree + s.card) := by
  classical
  obtain ⟨ns, hns, hn, hs, hd⟩ := exists_isProof_monomial_mul (F := [p])
    (List.mem_singleton_self p) (∑ i ∈ s, Finsupp.single (v i) 1)
  have hm : (∑ i ∈ s, Finsupp.single (v i) 1).degree = s.card := by simp
  exact ⟨ns ++ ls, h.comp hns (by simpa using hp), List.subset_append_right _ _,
    monomial_sum_one (R := R) s (fun i => Finsupp.single (v i) 1) ▸ List.mem_append_left _ hn,
    (size_append ns ls).trans_le (Nat.add_comm (size ns) _ ▸ Nat.add_le_add_left (hm ▸ hs) _),
    degree_append (R := R) .. ▸ max_le ((hm ▸ hd).trans (le_max_right _ _)) (le_max_left _ _)⟩

/-! ### Polynomials derivable in a given degree -/

section Derivable

variable {σ R : Type*} [CommRing R] {F : List (MvPolynomial σ R)} {d : ℕ}

/-- The lines of proofs from `F` of degree at most `d`, together with `0`. -/
def derivable (F : List (MvPolynomial σ R)) (d : ℕ) : Submodule R (MvPolynomial σ R) where
  carrier := {p | p = 0 ∨ ∃ ls, IsProof F ls ∧ p ∈ ls ∧ degree ls ≤ d}
  zero_mem' := .inl rfl
  add_mem' := by
    rintro p q (rfl | ⟨ls, hls, hp, hd⟩) hq
    · rwa [zero_add]
    rcases hq with rfl | ⟨ms, hms, hq, he⟩
    · rw [add_zero]
      exact .inr ⟨ls, hls, hp, hd⟩
    refine .inr ⟨(p + q) :: (ls ++ ms), ?_, List.mem_cons_self, ?_⟩
    · simpa using (hls.append hms).linear 1 1 (List.mem_append_left _ hp)
        (List.mem_append_right _ hq)
    · rw [degree_cons, degree_append]
      exact max_le ((totalDegree_add _ _).trans
        (max_le (degree_le_iff.1 hd p hp) (degree_le_iff.1 he q hq))) (max_le hd he)
  smul_mem' := by
    rintro a p (rfl | ⟨ls, hls, hp, hd⟩)
    · exact .inl (smul_zero a)
    refine .inr ⟨(a • p) :: ls, ?_, List.mem_cons_self, ?_⟩
    · simpa [smul_eq_C_mul] using hls.linear a 0 hp hp
    · rw [degree_cons]
      exact max_le ((totalDegree_smul_le _ _).trans (degree_le_iff.1 hd p hp)) hd

/-- A polynomial is derivable from `F` in degree `d` when it is `0` or a line of a proof from `F` of
degree at most `d`. -/
theorem mem_derivable {p : MvPolynomial σ R} :
    p ∈ derivable F d ↔ p = 0 ∨ ∃ ls, IsProof F ls ∧ p ∈ ls ∧ degree ls ≤ d :=
  Iff.rfl

/-- Every input of degree at most `d` lies in `derivable F d`. -/
theorem mem_derivable_of_mem {f : MvPolynomial σ R} (hf : f ∈ F) (hd : f.totalDegree ≤ d) :
    f ∈ derivable F d :=
  .inr ⟨[f], IsProof.nil.mem hf, List.mem_cons_self, by simpa using hd⟩

/-- Multiplying a derivable polynomial by a variable stays in `derivable F d` when the product
has degree at most `d`. -/
theorem X_mul_mem_derivable {v : σ} {p : MvPolynomial σ R} (hp : p ∈ derivable F d)
    (hd : (X v * p).totalDegree ≤ d) : X v * p ∈ derivable F d :=
  hp.elim (fun h => h ▸ by simp) fun ⟨_, hls, hp, hl⟩ =>
    .inr ⟨_, hls.mulVar v hp, List.mem_cons_self, degree_cons (R := R) .. ▸ max_le hd hl⟩

/-- Multiplying a derivable polynomial by any polynomial `r` stays in `derivable F d` when
`p.totalDegree + r.totalDegree ≤ d`. -/
theorem mul_mem_derivable {p r : MvPolynomial σ R} (hp : p ∈ derivable F d)
    (h : p.totalDegree + r.totalDegree ≤ d) : r * p ∈ derivable F d :=
  r.as_sum ▸ Finset.sum_mul r.support (fun m => monomial m (r.coeff m)) p ▸
    Submodule.sum_mem _ fun m hm => by
      obtain ⟨_, hls, hmem, -, hd⟩ := exists_isProof_monomial_mul (List.mem_singleton_self p) m
      simpa only [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one] using
        Submodule.smul_mem _ (r.coeff m) (hls.mem_of_degree_le (d := d)
          ((hd.trans (Nat.add_le_add_left (le_totalDegree hm) _)).trans h) (derivable F d)
          (fun _ hf _ => List.mem_singleton.1 hf ▸ hp) (fun _ _ => X_mul_mem_derivable) _ hmem)

/-- Any polynomial in `derivable F d` has a PC proof of degree at most `d`, provided `F` contains
at least one input of degree at most `d`. -/
theorem exists_isProof_of_mem_derivable {f p : MvPolynomial σ R} (hf : f ∈ F)
    (hfd : f.totalDegree ≤ d) (hp : p ∈ derivable F d) :
    ∃ ls, IsProof F ls ∧ p ∈ ls ∧ degree ls ≤ d :=
  hp.elim (fun h => h ▸ ⟨[0, f],
    by simpa using (IsProof.nil.mem hf).linear 0 0 List.mem_cons_self List.mem_cons_self,
    List.mem_cons_self, by simpa using hfd⟩) id

end Derivable

end Cslib.Logic.PL.PC
