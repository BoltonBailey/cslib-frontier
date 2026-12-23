/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Hypothesis
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The proof system `R` and gap decoding

For a decomposition `M = p ⊕ s ∘ q` the four kinds of certificates of Definition 5
(`Decomp.Cert`) refute the satisfiability of `u`. The instances with a certificate, for a
string `z` of length at most `t |u|`, form the set `ER`; it is in `NP`, since a certificate is a
string, a node, a few polynomial-time tests and a few satisfiable queries. An instance outside it
that is unsatisfiable is a *gap*. On a gap the search `V` of Lemma 6 decides the satisfiability of
every string whose self-reduction tree has nodes of length at most `t |u|`.

## Main definitions

* `Cslib.Complexity.TwoQueries.Decomp.ER`: the instances with a certificate.

## Main results

* `Cslib.Complexity.TwoQueries.Decomp.s_eq_false_of_mem_ER`: `R` is sound, its instances are
  unsatisfiable.
* `Cslib.Complexity.TwoQueries.Decomp.ER_mem_NP`: `ER` is in `NP`.
* `Cslib.Complexity.TwoQueries.Decomp.gap_decoding`: **Lemma 6** [Fortnow2026], for a
  decomposition of `M`.
* `Cslib.Complexity.TwoQueries.gap_decoding`: **Lemma 6** under the two-queries hypothesis: a
  polynomial-time `V` that accepts only satisfiable strings and decides the satisfiability of
  every string of length at most `|u|` when `u` is an unsatisfiable gap.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Decomp

variable {T : TreeSystem} (d : Decomp T)

/-- **The certificates of Definition 5 at a node `y`**, as one proposition. -/
private def CertAt (u z y : Str) : Prop :=
  (y.length ≤ T.depth u ∧ d.agr u z y = true ∧ T.s (d.q u z y false) = true ∧
      T.s (d.q u z y true) = true) ∨
    (y = [] ∧ d.agr u z [] = false ∧ d.prd u z [] = false ∧ d.hasSat u z [] = true) ∨
    (y.length = T.depth u ∧ d.agr u z y = false ∧ d.prd u z y ≠ T.leaf u y ∧
      d.hasSat u z y = true) ∨
    (y.length < T.depth u ∧ d.agr u z y = false ∧ d.agr u z (y ++ [false]) = false ∧
      d.agr u z (y ++ [true]) = false ∧
      d.prd u z y ≠ (d.prd u z (y ++ [false]) || d.prd u z (y ++ [true])) ∧
      d.hasSat u z y = true ∧ d.hasSat u z (y ++ [false]) = true ∧
      d.hasSat u z (y ++ [true]) = true)

private theorem cert_iff (u z : Str) : d.Cert u z ↔ ∃ y, d.CertAt u z y := by
  constructor
  · intro h
    cases h with
    | agree y hy ha h0 h1 => exact ⟨y, Or.inl ⟨hy, ha, h0, h1⟩⟩
    | root ha hp hs => exact ⟨[], Or.inr (Or.inl ⟨rfl, ha, hp, hs⟩)⟩
    | leaf y hy ha hp hs => exact ⟨y, Or.inr (Or.inr (Or.inl ⟨hy, ha, hp, hs⟩))⟩
    | node y hy ha ha0 ha1 hp hs hs0 hs1 =>
      exact ⟨y, Or.inr (Or.inr (Or.inr ⟨hy, ha, ha0, ha1, hp, hs, hs0, hs1⟩))⟩
  · rintro ⟨y, ⟨hy, ha, h0, h1⟩ | ⟨-, ha, hp, hs⟩ | ⟨hy, ha, hp, hs⟩ |
      ⟨hy, ha, ha0, ha1, hp, hs, hs0, hs1⟩⟩
    · exact .agree y hy ha h0 h1
    · exact .root ha hp hs
    · exact .leaf y hy ha hp hs
    · exact .node y hy ha ha0 ha1 hp hs hs0 hs1

/-- **The instances with a proof in `R`**: some string of length at most `t |u|` has a
certificate for `u`. -/
def ER (t : ℕ → ℕ) : Set Str := {u | ∃ z : Str, z.length ≤ t u.length ∧ d.Cert u z}

/-- **Soundness of `R`**: an instance with a proof is unsatisfiable. -/
theorem s_eq_false_of_mem_ER {t : ℕ → ℕ} {u : Str} (h : u ∈ d.ER t) : T.s u = false := by
  obtain ⟨z, -, hc⟩ := h
  exact d.s_eq_false_of_cert hc

/-- A node with a certificate is at most as deep as the instance. -/
private theorem CertAt.length_le {u z y : Str} (h : d.CertAt u z y) : y.length ≤ T.depth u := by
  rcases h with h | h | h | h
  · exact h.1
  · simp [h.1]
  · exact h.1.le
  · exact h.1.le

section NP

variable {d}

/-- A satisfiable query at a computed node is an `NP` condition. -/
private theorem query_mem_NP (hT : T.IsPoly) (hd : d.IsPoly) {fy : Str × Str × Str → Str}
    (hfy : ComputableInPolyTime fy (encProd encBits (encProd encBits encBits)) encBits)
    (b : Bool) :
    {x : Str × Str × Str | T.s (d.q x.1 x.2.1 (fy x) b) = true} ∈
      NP (encProd encBits (encProd encBits encBits)) := by
  refine PolyTimeReducible.mem_NP (B := encCNF '' SAT)
    ⟨fun x => d.q x.1 x.2.1 (fy x) b, ?_, fun x => hT.s_iff _⟩ image_SAT_mem_NP
  exact hd.q_pt' (fu := fun x => x.1) (fz := fun x => x.2.1) (fy := fy) (by polytime)
    (by polytime) hfy (ComputableInPolyTime.const b)

/-- `hasSat` at a computed node is an `NP` condition. -/
private theorem hasSat_mem_NP (hT : T.IsPoly) (hd : d.IsPoly) {fy : Str × Str × Str → Str}
    (hfy : ComputableInPolyTime fy (encProd encBits (encProd encBits encBits)) encBits) :
    {x : Str × Str × Str | d.hasSat x.1 x.2.1 (fy x) = true} ∈
      NP (encProd encBits (encProd encBits encBits)) := by
  have := union_mem_NP (query_mem_NP hT hd hfy false) (query_mem_NP hT hd hfy true)
  convert this using 1
  ext x
  simp [hasSat]

/-- **The certificates form a problem in `NP`.** -/
private theorem certAt_mem_NP (hT : T.IsPoly) (hd : d.IsPoly) :
    {x : Str × Str × Str | d.CertAt x.1 x.2.1 x.2.2} ∈
      NP (encProd encBits (encProd encBits encBits)) := by
  have _ := hT
  have _ := hd
  have guard (c : Str × Str × Str → Bool)
      (hc : ComputableInPolyTime c (encProd encBits (encProd encBits encBits)) encBool)
      {S : Set (Str × Str × Str)} (hS : S ∈ NP (encProd encBits (encProd encBits encBits))) :
      {x | c x = true ∧ x ∈ S} ∈ NP (encProd encBits (encProd encBits encBits)) :=
    mem_NP_of_guard hc hS fun _ => Iff.rfl
  have c1 := guard (fun x => decide (x.2.2.length ≤ T.depth x.1) && d.agr x.1 x.2.1 x.2.2)
    (by polytime) (inter_mem_NP (query_mem_NP hT hd (fy := fun x => x.2.2) (by polytime) false)
      (query_mem_NP hT hd (fy := fun x => x.2.2) (by polytime) true))
  have c2 := guard (fun x => decide (x.2.2 = []) && !d.agr x.1 x.2.1 [] && !d.prd x.1 x.2.1 [])
    (by polytime) (hasSat_mem_NP hT hd (fy := fun _ => []) (by polytime))
  have c3 := guard (fun x => decide (x.2.2.length = T.depth x.1) && !d.agr x.1 x.2.1 x.2.2 &&
      decide (d.prd x.1 x.2.1 x.2.2 ≠ T.leaf x.1 x.2.2))
    (by polytime) (hasSat_mem_NP hT hd (fy := fun x => x.2.2) (by polytime))
  have c4 := guard (fun x => decide (x.2.2.length < T.depth x.1) && !d.agr x.1 x.2.1 x.2.2 &&
      !d.agr x.1 x.2.1 (x.2.2 ++ [false]) && !d.agr x.1 x.2.1 (x.2.2 ++ [true]) &&
      decide (d.prd x.1 x.2.1 x.2.2 ≠ (d.prd x.1 x.2.1 (x.2.2 ++ [false]) ||
        d.prd x.1 x.2.1 (x.2.2 ++ [true]))))
    (by polytime) (inter_mem_NP (hasSat_mem_NP hT hd (fy := fun x => x.2.2) (by polytime))
      (inter_mem_NP (hasSat_mem_NP hT hd (fy := fun x => x.2.2 ++ [false]) (by polytime))
        (hasSat_mem_NP hT hd (fy := fun x => x.2.2 ++ [true]) (by polytime))))
  convert union_mem_NP c1 (union_mem_NP c2 (union_mem_NP c3 c4)) using 1
  ext x
  simp [CertAt, and_assoc]

/-- The length of the nodes of a bounded string. -/
private theorem exists_node_bound (hT : T.IsPoly) :
    ∃ t : Polynomial ℕ, ∀ z y : Str, y.length ≤ T.depth z →
      (T.sub z y).length ≤ t.eval z.length := by
  obtain ⟨s, hs⟩ := hT.depth_pt.exists_polynomial_eval_length_le Polynomial.X
  obtain ⟨P, hP⟩ := hT.sub_pt.exists_polynomial_eval_length_le Polynomial.X
  refine ⟨P.comp (2 * Polynomial.X + s + 2), fun z y hy => ?_⟩
  have h1 := hP (z, y)
  have h2 := hs z
  simp only [Polynomial.eval_X, encBits_apply] at h1 h2
  rw [Polynomial.eval_comp]
  refine h1.trans (P.eval_mono ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  have : T.depth z ≤ (encUnary (T.depth z)).length := by simp [encUnary_apply]
  enc_len

/-- **`R` is a proof system in `NP`**: the instances with a proof of bounded length are in `NP`. -/
theorem ER_mem_NP (hT : T.IsPoly) (hd : d.IsPoly) (t : Polynomial ℕ) :
    d.ER t.eval ∈ NP encBits := by
  obtain ⟨s, hs⟩ := hT.depth_pt.exists_polynomial_eval_length_le Polynomial.X
  have hdepth : ∀ u : Str, T.depth u ≤ s.eval u.length := fun u => by
    have := hs u
    simp only [Polynomial.eval_X, encBits_apply] at this
    exact le_trans (by simp [encUnary_apply]) this
  have hB : {x : Str × Str × Str | x.2.1.length ≤ t.eval x.1.length ∧
      d.CertAt x.1 x.2.1 x.2.2} ∈ NP (encProd encBits (encProd encBits encBits)) := by
    have _ := unary_eval t
    exact mem_NP_of_guard (c := fun x => decide (x.2.1.length ≤ t.eval x.1.length))
      (by polytime) (certAt_mem_NP hT hd) fun _ => by simp
  have h := mem_NP_setOf_exists_mem (enc := encBits) (encW := encProd encBits encBits)
    (Decoder.pair Decoder.bits Decoder.bits) hB (2 * t + 2 * s + 2)
  convert h using 1
  ext u
  simp only [ER, Set.mem_ofPred_eq, cert_iff]
  constructor
  · rintro ⟨z, hz, y, hy⟩
    refine ⟨(z, y), ?_, hz, hy⟩
    have := (hy.length_le).trans (hdepth u)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, encBits_apply]
    enc_len
  · rintro ⟨⟨z, y⟩, -, hz, hy⟩
    exact ⟨z, hz, y, hy⟩

end NP

/-- **Lemma 6 (gap decoding)** [Fortnow2026]. There are a problem `E` in `NP`, whose members are
unsatisfiable (the instances with a proof in `R`), and a polynomial-time `V` that accepts only
satisfiable strings and, for an unsatisfiable instance `u` outside `E` (a *gap*), accepts exactly
the satisfiable strings of length at most `|u|`. -/
theorem gap_decoding (hT : T.IsPoly) (hd : d.IsPoly) :
    ∃ (E : Set Str) (V : Str × Str → Bool), E ∈ NP encBits ∧
      (∀ u ∈ E, u ∉ encCNF '' SAT) ∧
      ComputableInPolyTime V (encProd encBits encBits) encBool ∧
      (∀ u z, V (u, z) = true → z ∈ encCNF '' SAT) ∧
      ∀ u z, u ∉ encCNF '' SAT → u ∉ E → z.length ≤ u.length →
        (V (u, z) = true ↔ z ∈ encCNF '' SAT) := by
  obtain ⟨t, ht⟩ := exists_node_bound hT
  refine ⟨d.ER t.eval, fun x => d.V x.1 x.2, ER_mem_NP hT hd t, fun u hu hmem => ?_,
    V_polyTime hT hd, fun u z h => (hT.s_iff z).1 (d.s_eq_true_of_V h), fun u z hu hE hz => ?_⟩
  · have := d.s_eq_false_of_mem_ER hu
    exact absurd ((hT.s_iff u).2 hmem) (by simp [this])
  · have hu' : T.s u = false := by
      cases h : T.s u
      · rfl
      · exact absurd ((hT.s_iff u).1 h) hu
    have key : d.V u z = T.s z := by
      refine d.V_eq_of_gap hu' fun y hy hc => hE ⟨T.sub z y, ?_, hc⟩
      exact (ht z y hy).trans (t.eval_mono hz)
    change d.V u z = true ↔ _
    rw [key, hT.s_iff]

end Decomp

/-- **Lemma 6 (gap decoding)** [Fortnow2026], under the two-queries hypothesis
`P ^ NP[2] ⊆ P ^ NP[1]`. There are a problem `E` in `NP` of unsatisfiable formulas (the instances
with a proof in the proof system `R`) and a polynomial-time `V` such that `V (u, z)` accepts only
satisfiable `z`, and for an unsatisfiable `u` outside `E` (a *gap*) accepts exactly the satisfiable
`z` of length at most `|u|`.

This is proved for formulas in conjunctive normal form (`encCNF '' SAT`) in place of the circuits
of the paper; the argument only uses the self-reduction tree of an `NP`-complete problem. -/
theorem gap_decoding (H : TwoQueryHypothesis) :
    ∃ (E : Set Str) (V : Str × Str → Bool), E ∈ NP encBits ∧
      (∀ u ∈ E, u ∉ encCNF '' SAT) ∧
      ComputableInPolyTime V (encProd encBits encBits) encBool ∧
      (∀ u z, V (u, z) = true → z ∈ encCNF '' SAT) ∧
      ∀ u z, u ∉ encCNF '' SAT → u ∉ E → z.length ≤ u.length →
        (V (u, z) = true ↔ z ∈ encCNF '' SAT) := by
  obtain ⟨T, hT⟩ := exists_isPoly
  obtain ⟨d, hd⟩ := exists_decomp hT H
  exact d.gap_decoding hT hd

end Cslib.Complexity.TwoQueries
