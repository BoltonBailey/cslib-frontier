/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear

/-!
# A dictionary of small factors for a syntactically multilinear circuit

A syntactically multilinear arithmetic circuit with `s` gates computes, under every specialization
of its inputs, a sum of `L` terms `c_ℓ ∏_{f ∈ P_ℓ} P_f`. Each factor `P_f` comes from a fixed
*dictionary* of labels `f`, and involves only the variables of an *assigned scope* `A_f` with
`1 ≤ |A_f| ≤ t`. The scopes of the labels of each term partition the variables. The dictionary has
at most `(n + s) (s + 1) + ν` labels, where `ν` counts the variables, and
`L ≤ (2 s + 2) ^ (2 ⌊ν / t⌋)`. The labels, their scopes and the sets `P_ℓ` depend only on the
circuit and on the variables of its inputs, not on the specialization. This is the dictionary lemma
of #8623 [Anonymous, Lemma 16][Anonymous2026MonotoneCNF].

**Scopes and levels.** The inputs are specialized to polynomials `ρ i` in pairwise disjoint sets
`V i` of at most `t` variables. The *scope* of a wire is the union of the sets `V i` of the inputs
reaching it, and its *level* is `⌊|scope| / t⌋`. A wire is *small* when its scope has at most `t`
variables, and *large* otherwise.

**Prefix sums.** Expand a large gate along its arguments, both arguments of an addition and the
argument of larger scope of a multiplication, and stop on an argument as soon as it is small or its
level drops. The polynomial at a large wire `w` is then a sum over the gates `j` of its level below
it, of a *prefix* polynomial `Q^w_j` times the *stopped part* of `j`: the sum of its stopping
arguments for an addition, and its product when its arguments stop for a multiplication. The prefix
involves only the variables of `scope w \ scope j`, fewer than `t` since the levels agree.

**The expansion.** Expanding every large factor of the stopped parts again gives the terms. Each
round lowers the level, so the expansion of `w` has at most `(2 s + 2) ^ (2 level w - 1)` terms:
each of the at most `s` gates of the level of `w` contributes at most
`2 (2 s + 2) ^ (2 level w - 2)` terms, by the bound for its arguments, whose levels add up to at
most the level of `w` across a multiplication. The labels are the small wires, the prefixes
`(w, j)` and the variables, padded to cover every variable with a factor `1`; factors with empty
scope are constants and go into the coefficients.

## Main results

* `Cslib.Circuits.Circuit.exists_dictionary`: the dictionary lemma.

## References

* [Anonymous, *A monotone 2-CNF with an exponential lower bound for syntactically multilinear
  circuits*, Lemma 16][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits

open MvPolynomial

universe u v

variable {F : Type u} {τ K : Type*} [CommSemiring K] [DecidableEq τ] {n g : ℕ}

namespace Dictionary

/-! ### Scopes and levels -/

variable (p : Program (arithSignature F) n g) (V : Fin n → Finset τ) (t : ℕ)

/-- The *level* of a wire: the number of variables of its scope, divided by `t`. -/
private abbrev level (w : Wire n g) : ℕ :=
  (p.scope V w).card / t

/-- The expansion of a gate of level `ℓ` stops on the argument `u`: it is small, or of lower
level. -/
private abbrev Stops (ℓ : ℕ) (u : Wire n g) : Prop :=
  (p.scope V u).card ≤ t ∨ (p.scope V u).card / t < ℓ

/-- The gate `j` is *eligible* below the wire `w`: it is large, of the same level, and its scope
lies in that of `w`. -/
private abbrev Eligible (w : Wire n g) (j : Fin g) : Prop :=
  p.scope V (.gate j) ⊆ p.scope V w ∧ (p.scope V (.gate j)).card / t = (p.scope V w).card / t ∧
    t < (p.scope V (.gate j)).card

/-- The labels: the small wires, the prefixes `(w, j)` and the variables. -/
private abbrev Label (n g : ℕ) (τ : Type*) := Wire n g ⊕ (Wire n g × Fin g) ⊕ τ

/-- The assigned scope of a label. -/
private def labelScope : Label n g τ → Finset τ
  | .inl u => p.scope V u
  | .inr (.inl (w, j)) => p.scope V w \ p.scope V (.gate j)
  | .inr (.inr x) => {x}

/-- The terms of the stopped part of a line, from the terms `rec u` of each wire `u`. -/
private def stopTerms (rec : Wire n g → Multiset (Multiset (Label n g τ))) (ℓ : ℕ) :
    Line (arithSignature F) n g → Multiset (Multiset (Label n g τ))
  | ⟨.add, a⟩ => ∑ c, if Stops p V t ℓ (a c) then rec (a c) else 0
  | ⟨.mul, a⟩ => if ∀ c, Stops p V t ℓ (a c) then
      (rec (a 0) ×ˢ rec (a 1)).map fun x => x.1 + x.2 else 0
  | ⟨.const _, _⟩ => 0

/-- The terms of the expansion of a wire, with `m` rounds. -/
private def termsAt : ℕ → Wire n g → Multiset (Multiset (Label n g τ))
  | 0, w => {{.inl w}}
  | m + 1, w => if (p.scope V w).card ≤ t then {{.inl w}} else
      ∑ j : Fin g, if Eligible p V t w j then
        (stopTerms p V t (termsAt m) (level p V t (.gate j)) (p.lines j)).map
          (Multiset.cons (.inr (.inl (w, j)))) else 0

/-- The stopped part of a line, from the polynomials `P u` at the wires. -/
private noncomputable def stopPoly (P : Wire n g → MvPolynomial τ K) (ℓ : ℕ) :
    Line (arithSignature F) n g → MvPolynomial τ K
  | ⟨.add, a⟩ => ∑ c, if Stops p V t ℓ (a c) then P (a c) else 0
  | ⟨.mul, a⟩ => if ∀ c, Stops p V t ℓ (a c) then P (a 0) * P (a 1) else 0
  | ⟨.const _, _⟩ => 0

/-- The sum of the terms, each the product of the polynomials of its labels. -/
private noncomputable def evalSum (lab : Label n g τ → MvPolynomial τ K) :
    Multiset (Multiset (Label n g τ)) →+ MvPolynomial τ K :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun T => (T.map lab).prod)

omit [DecidableEq τ] in
private theorem evalSum_apply (lab : Label n g τ → MvPolynomial τ K)
    (M : Multiset (Multiset (Label n g τ))) :
    evalSum lab M = (M.map fun T => (T.map lab).prod).sum :=
  rfl

omit [DecidableEq τ] in
private theorem evalSum_singleton (lab : Label n g τ → MvPolynomial τ K) (f : Label n g τ) :
    evalSum lab {{f}} = lab f := by simp [evalSum_apply]

omit [DecidableEq τ] in
private theorem evalSum_product (lab : Label n g τ → MvPolynomial τ K)
    (M N : Multiset (Multiset (Label n g τ))) :
    evalSum lab ((M ×ˢ N).map fun x => x.1 + x.2) = evalSum lab M * evalSum lab N := by
  induction M using Multiset.induction_on with
  | empty => simp [evalSum_apply]
  | cons T M ih =>
    rw [Multiset.cons_product, Multiset.map_add, map_add, ih, Multiset.map_map]
    simp only [evalSum_apply, Multiset.map_cons, Multiset.sum_cons, add_mul, Multiset.map_map,
      Function.comp_def, Multiset.map_add, Multiset.prod_add, Multiset.sum_map_mul_left]

/-- The stopped part is the sum of its terms. -/
private theorem evalSum_stopTerms (lab : Label n g τ → MvPolynomial τ K)
    (rec : Wire n g → Multiset (Multiset (Label n g τ))) (P : Wire n g → MvPolynomial τ K)
    (h : ∀ u, evalSum lab (rec u) = P u) (ℓ : ℕ) :
    ∀ l : Line (arithSignature F) n g, evalSum lab (stopTerms p V t rec ℓ l) = stopPoly p V t P ℓ l
  | ⟨.add, _⟩ => by simp [stopTerms, stopPoly, apply_ite (evalSum lab), h]
  | ⟨.mul, _⟩ => by
    simp only [stopTerms, stopPoly]
    split_ifs <;> simp [evalSum_product, h]
  | ⟨.const _, _⟩ => by simp [stopTerms, stopPoly]

/-! ### Facts about scopes -/

variable {p V t}

/-- An eligible gate has fewer than `t` variables outside its scope. -/
private theorem card_sdiff_lt {w : Wire n g} {j : Fin g} (ht : 0 < t) (h : Eligible p V t w j) :
    (p.scope V w \ p.scope V (.gate j)).card < t := by
  have := Nat.div_add_mod (p.scope V w).card t
  have h2 := Nat.div_add_mod (p.scope V (.gate j)).card t
  have := Nat.mod_lt (p.scope V w).card ht
  have := Finset.card_sdiff_add_card_eq_card h.1
  rw [h.2.1] at h2
  omega

/-- A large wire has positive level. -/
private theorem one_le_level {w : Wire n g} (ht : 0 < t) (h : t < (p.scope V w).card) :
    1 ≤ level p V t w :=
  (Nat.one_le_div_iff ht).2 h.le

/-! ### Prefix sums -/

section Prefix

variable {φ : F → K} {ρ : Fin n → MvPolynomial τ K}

/-- **Prefix sums.** The polynomial at a large wire `w` is a sum over the eligible gates `j` of a
prefix polynomial in the variables of `scope w \ scope j` times the stopped part of `j`. -/
private theorem exists_prefix (hp : p.IsDecomposableAt (· = .mul))
    (hV : Pairwise fun i j => Disjoint (V i) (V j)) (hvars : ∀ i, (ρ i).vars ⊆ V i)
    (hdeg : ∀ i, ρ i ∈ restrictDegree τ K 1) (hVt : ∀ i, (V i).card ≤ t) :
    ∀ w, t < (p.scope V w).card → ∃ Q : Fin g → MvPolynomial τ K,
      (∀ j, (Q j).vars ⊆ p.scope V w \ p.scope V (.gate j)) ∧
      (∀ j, ¬Eligible p V t w j → Q j = 0) ∧
      p.trace (arithInterpretationWith F (C ∘ φ)) ρ w =
        ∑ j, Q j * stopPoly p V t (p.trace (arithInterpretationWith F (C ∘ φ)) ρ)
          (level p V t (.gate j)) (p.lines j) := by
  classical
  set P := p.trace (arithInterpretationWith F (C ∘ φ)) ρ with hP
  refine p.wire_induction (fun i hi => absurd (hVt i) (by rw [Program.scope_input] at hi; omega))
    (fun k ih hk => ?_)
  let e : Fin g → MvPolynomial τ K := Pi.single k 1
  have hev (j) : (e j).vars ⊆ p.scope V (.gate k) \ p.scope V (.gate j) := by
    by_cases h : j = k <;> simp [e, h]
  have hez (j) (hj : ¬Eligible p V t (.gate k) j) : e j = 0 := by
    simp [e, show j ≠ k from fun h => hj (h.symm ▸ ⟨subset_rfl, rfl, hk⟩)]
  have hes : ∑ j, e j * stopPoly p V t P (level p V t (.gate j)) (p.lines j) =
      stopPoly p V t P (level p V t (.gate k)) (p.lines k) := by simp [e, Pi.single_apply]
  have harg (s) : ∃ Q : Fin g → MvPolynomial τ K,
      (∀ j, (Q j).vars ⊆ p.scope V (.gate k) \ p.scope V (.gate j)) ∧
      (∀ j, ¬Eligible p V t ((p.lines k).wires s) j → Q j = 0) ∧
      (∀ j, ¬Eligible p V t (.gate k) j → Q j = 0) ∧
      (if Stops p V t (level p V t (.gate k)) ((p.lines k).wires s) then 0
        else P ((p.lines k).wires s)) =
        ∑ j, Q j * stopPoly p V t P (level p V t (.gate j)) (p.lines j) := by
    by_cases hs : Stops p V t (level p V t (.gate k)) ((p.lines k).wires s)
    · exact ⟨0, by simp, by simp, by simp, by simp [hs]⟩
    · have hsubk := Program.scope_wires_subset V p k s
      obtain ⟨hlarge, hle⟩ : t < (p.scope V ((p.lines k).wires s)).card ∧
          level p V t (.gate k) ≤ level p V t ((p.lines k).wires s) := by simpa [Stops] using hs
      obtain ⟨Q, hQv, hQz, hQ⟩ := ih s hlarge
      exact ⟨Q, fun j => (hQv j).trans (Finset.sdiff_subset_sdiff hsubk subset_rfl), hQz,
        fun j hj => hQz j fun he => hj ⟨he.1.trans hsubk,
          he.2.1.trans (le_antisymm (Nat.div_le_div_right (Finset.card_le_card hsubk)) hle),
          he.2.2⟩,
        by rw [ite_eq_right hs, hQ]⟩
  have hgate : P (.gate k) = arithInterpretationWith F (C ∘ φ) (p.lines k).op
      (fun s => P ((p.lines k).wires s)) := p.trace_gate (arithInterpretationWith F (C ∘ φ)) ρ k
  have hdec := fun (h : (p.lines k).op = .mul) {a b} (hab : a ≠ b) => hp.disjoint h hab
  have hsub := Program.scope_wires_subset V p k
  have hscope := Program.scope_gate V p k
  revert hes harg hgate hdec hsub hscope
  generalize p.lines k = l
  obtain ⟨op, a⟩ := l
  intro hes harg hgate hdec hsub hscope
  cases op with
  | const _ => simp [hscope] at hk
  | add =>
    choose Qc hQcv _ hQcz hQc using harg
    refine ⟨e + Qc 0 + Qc 1, fun j => (vars_add_subset _ _).trans (Finset.union_subset
        ((vars_add_subset _ _).trans (Finset.union_subset (hev j) (hQcv 0 j))) (hQcv 1 j)),
      fun j hj => by simp [hez j hj, hQcz 0 j hj, hQcz 1 j hj], ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hes, ← hQc 0, ← hQc 1, hgate, stopPoly, Fin.sum_univ_two, arithInterpretationWith_add]
    split_ifs <;> simp only [add_zero, zero_add]
    exact add_comm _ _
  | mul =>
    by_cases hall : ∀ c, Stops p V t (level p V t (.gate k)) (a c)
    · exact ⟨e, hev, hez, (hgate.trans (by simp [stopPoly, hall])).trans hes.symm⟩
    obtain ⟨c, hc⟩ := not_forall.mp hall
    let o : Fin 2 := 1 - c
    obtain ⟨Q, hQv, hQzc, hQz, hQ⟩ := harg c
    rw [ite_eq_right hc] at hQ
    have hvo : (P (a o)).vars ⊆ p.scope V (a o) :=
      (p.vars_trace_subset_and_mem_restrictDegree hp φ ρ V hV hvars hdeg (a o)).1
    refine ⟨fun j => Q j * P (a o), fun j => ?_, fun j hj => by simp [hQz j hj], ?_⟩
    · by_cases he : Eligible p V t (a c) j
      · exact (vars_mul _ _).trans (Finset.union_subset (hQv j) fun x hx =>
          Finset.mem_sdiff.mpr ⟨hsub o (hvo hx), fun hxj =>
            Finset.disjoint_left.mp
              (Program.disjoint_scope hV (hdec rfl (by fin_cases c <;> simp [o])))
              (he.1 hxj) (hvo hx)⟩)
      · simp [hQzc j he]
    · rw [show P (.gate k) = P (a c) * P (a o) by
          fin_cases c
          · simpa [o] using hgate
          · simpa [o] using hgate.trans (mul_comm _ _),
        hQ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring

end Prefix

/-! ### The expansion -/

/-- **The expansion is correct.** If the polynomial at every large wire is the sum over the gates
of the prefix labels times the stopped parts, then every expansion sums to the polynomial at its
wire. -/
private theorem evalSum_termsAt (lab : Label n g τ → MvPolynomial τ K)
    (P : Wire n g → MvPolynomial τ K) (hinl : ∀ u, lab (.inl u) = P u)
    (hpre : ∀ w, t < (p.scope V w).card →
      (∀ j, ¬Eligible p V t w j → lab (.inr (.inl (w, j))) = 0) ∧
      P w = ∑ j, lab (.inr (.inl (w, j))) * stopPoly p V t P (level p V t (.gate j)) (p.lines j)) :
    ∀ m w, evalSum lab (termsAt p V t m w) = P w
  | 0, w => by simp [termsAt, evalSum_singleton, hinl]
  | m + 1, w => by
    rw [termsAt]
    split_ifs with hw
    · simp [evalSum_singleton, hinl]
    · obtain ⟨hz, hP⟩ := hpre w (not_le.mp hw)
      rw [map_sum, hP]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · simp only [evalSum_apply, Multiset.map_map, Function.comp_def, Multiset.map_cons,
          Multiset.prod_cons, Multiset.sum_map_mul_left]
        rw [← evalSum_apply, evalSum_stopTerms p V t lab _ P (evalSum_termsAt lab P hinl hpre m)]
      · simp [hz j hj]

variable (p V) in
/-- A term *fits* in `S` when the scopes of its labels are disjoint, counted with multiplicity,
and lie in `S`. -/
private def Fits (S : Finset τ) (T : Multiset (Label n g τ)) : Prop :=
  (T.bind fun f => (labelScope p V f).val).Nodup ∧ ∀ f ∈ T, labelScope p V f ⊆ S

private theorem fits_singleton (u : Wire n g) : Fits p V (p.scope V u) {.inl u} :=
  ⟨by simpa [labelScope] using (p.scope V u).nodup, by simp [labelScope]⟩

private theorem Fits.mem {S : Finset τ} {T : Multiset (Label n g τ)} (h : Fits p V S T) {x : τ}
    (hx : x ∈ T.bind fun f => (labelScope p V f).val) : x ∈ S :=
  let ⟨f, hf, hxf⟩ := Multiset.mem_bind.mp hx
  h.2 f hf hxf

private theorem Fits.add {S₁ S₂ S : Finset τ} {T₁ T₂ : Multiset (Label n g τ)}
    (h₁ : Fits p V S₁ T₁) (h₂ : Fits p V S₂ T₂) (hd : Disjoint S₁ S₂) (hS₁ : S₁ ⊆ S)
    (hS₂ : S₂ ⊆ S) : Fits p V S (T₁ + T₂) :=
  ⟨by rw [Multiset.add_bind, Multiset.nodup_add]
      exact ⟨h₁.1, h₂.1, Multiset.disjoint_left.mpr fun hx₁ hx₂ =>
        Finset.disjoint_left.mp hd (h₁.mem hx₁) (h₂.mem hx₂)⟩,
    fun f hf => (Multiset.mem_add.mp hf).elim (fun h => (h₁.2 f h).trans hS₁)
      (fun h => (h₂.2 f h).trans hS₂)⟩

private theorem Fits.cons {S S' : Finset τ} {T : Multiset (Label n g τ)} (h : Fits p V S T)
    {f : Label n g τ} (hd : Disjoint (labelScope p V f) S) (hf : labelScope p V f ⊆ S')
    (hS : S ⊆ S') : Fits p V S' (f ::ₘ T) :=
  Multiset.singleton_add f T ▸
    Fits.add ⟨by simpa using (labelScope p V f).nodup, by simp⟩ h hd hf hS

/-- The terms of a stopped part fit in the scope of its gate. -/
private theorem fits_stopTerms (hp : p.IsDecomposableAt (· = .mul))
    (hV : Pairwise fun i j => Disjoint (V i) (V j))
    {rec : Wire n g → Multiset (Multiset (Label n g τ))}
    (h : ∀ u, ∀ T ∈ rec u, Fits p V (p.scope V u) T) (ℓ : ℕ) (k : Fin g) :
    ∀ T ∈ stopTerms p V t rec ℓ (p.lines k), Fits p V (p.scope V (.gate k)) T := by
  have hsub := Program.scope_wires_subset V p k
  have hdec := fun (h : (p.lines k).op = .mul) {a b} (hab : a ≠ b) => hp.disjoint h hab
  revert hsub hdec
  generalize p.lines k = l
  obtain ⟨op, a⟩ := l
  intro hsub hdec T hT
  cases op with
  | const _ => simp [stopTerms] at hT
  | add =>
    obtain ⟨c, -, hc⟩ := Multiset.mem_sum.mp hT
    split_ifs at hc
    · exact ⟨(h _ T hc).1, fun f hf => ((h _ T hc).2 f hf).trans (hsub c)⟩
    · simp at hc
  | mul =>
    simp only [stopTerms] at hT
    split_ifs at hT
    · obtain ⟨⟨T₀, T₁⟩, hx, rfl⟩ := Multiset.mem_map.mp hT
      exact (h _ _ (Multiset.mem_product.mp hx).1).add (h _ _ (Multiset.mem_product.mp hx).2)
        (Program.disjoint_scope hV (hdec rfl Fin.zero_ne_one)) (hsub 0) (hsub 1)
    · simp at hT

/-- The labels of a stopped part satisfy a property satisfied by the labels of the terms of every
argument on which the expansion stops. -/
private theorem forall_mem_stopTerms {rec : Wire n g → Multiset (Multiset (Label n g τ))}
    {ℓ : ℕ} {Pr : Label n g τ → Prop} (h : ∀ u, Stops p V t ℓ u → ∀ T ∈ rec u, ∀ f ∈ T, Pr f) :
    ∀ l : Line (arithSignature F) n g, ∀ T ∈ stopTerms p V t rec ℓ l, ∀ f ∈ T, Pr f
  | ⟨.const _, _⟩, _, hT, _, _ => by simp [stopTerms] at hT
  | ⟨.add, a⟩, T, hT, f, hf => by
    obtain ⟨c, -, hc⟩ := Multiset.mem_sum.mp hT
    split_ifs at hc with hs
    · exact h _ hs T hc f hf
    · simp at hc
  | ⟨.mul, a⟩, T, hT, f, hf => by
    simp only [stopTerms] at hT
    split_ifs at hT with hs
    · obtain ⟨⟨T₀, T₁⟩, hx, rfl⟩ := Multiset.mem_map.mp hT
      exact (Multiset.mem_add.mp hf).elim (h _ (hs 0) _ (Multiset.mem_product.mp hx).1 f)
        (h _ (hs 1) _ (Multiset.mem_product.mp hx).2 f)
    · simp at hT

/-- The terms of an expansion fit in the scope of its wire. -/
private theorem fits_termsAt (hp : p.IsDecomposableAt (· = .mul))
    (hV : Pairwise fun i j => Disjoint (V i) (V j)) :
    ∀ m w, ∀ T ∈ termsAt p V t m w, Fits p V (p.scope V w) T
  | 0, w, T, hT => (Multiset.mem_singleton.mp hT) ▸ fits_singleton w
  | m + 1, w, T, hT => by
    rw [termsAt] at hT
    split_ifs at hT with hw
    · exact (Multiset.mem_singleton.mp hT) ▸ fits_singleton w
    · obtain ⟨j, -, hj⟩ := Multiset.mem_sum.mp hT
      split_ifs at hj with he
      · obtain ⟨T', hT', rfl⟩ := Multiset.mem_map.mp hj
        exact (fits_stopTerms hp hV (fits_termsAt hp hV m) _ j T' hT').cons
          Finset.sdiff_disjoint Finset.sdiff_subset he.1
      · simp at hj

/-- With enough rounds, every label of an expansion has at most `t` variables. -/
private theorem card_labelScope_le (ht : 0 < t) :
    ∀ m w, ((p.scope V w).card ≤ t ∨ level p V t w ≤ m) →
      ∀ T ∈ termsAt p V t m w, ∀ f ∈ T, (labelScope p V f).card ≤ t
  | 0, w, hw, T, hT, f, hf => by
    obtain rfl := Multiset.mem_singleton.mp hT
    obtain rfl := Multiset.mem_singleton.mp hf
    exact hw.elim id fun h => ((Nat.div_eq_zero_iff.mp (Nat.le_zero.mp h)).resolve_left ht.ne').le
  | m + 1, w, hw, T, hT, f, hf => by
    rw [termsAt] at hT
    split_ifs at hT with hs
    · simp_all [labelScope]
    · obtain ⟨j, -, hj⟩ := Multiset.mem_sum.mp hT
      split_ifs at hj with he
      · obtain ⟨T', hT', rfl⟩ := Multiset.mem_map.mp hj
        rcases Multiset.mem_cons.mp hf with rfl | hf
        · exact (card_sdiff_lt ht he).le
        · refine forall_mem_stopTerms (fun u hu => card_labelScope_le ht m u ?_) _ T' hT' f hf
          exact hu.imp_right fun hu => by
            have h1 := he.2.1
            have h2 := hw.resolve_left hs
            dsimp only [level] at h2 hu ⊢
            omega
      · simp at hj

/-! ### The count -/

/-- A small wire expands to itself. -/
private theorem termsAt_of_small {w : Wire n g} (hw : (p.scope V w).card ≤ t) :
    ∀ m, termsAt p V t m w = {{.inl w}}
  | 0 => rfl
  | m + 1 => by simp only [termsAt, hw, ↓reduceIte]

/-- **The count.** With `B = 2 g + 2`, the expansion of a large wire with enough rounds has at most
`B ^ (2 level - 1)` terms: each of the at most `g` eligible gates contributes at most
`2 B ^ (2 level - 2)` terms. -/
private theorem card_termsAt (ht : 0 < t) (hp : p.IsDecomposableAt (· = .mul))
    (hV : Pairwise fun i j => Disjoint (V i) (V j)) :
    ∀ m w, level p V t w ≤ m → t < (p.scope V w).card →
      (2 * g + 2) * Multiset.card (termsAt p V t m w) ≤ (2 * g + 2) ^ (2 * level p V t w)
  | 0, w, hlev, hw => absurd hlev (by have := one_le_level ht hw; omega)
  | m + 1, w, hlev, hw => by
    set B := 2 * g + 2
    have hL := one_le_level ht hw
    let exp (u : Wire n g) : ℕ := if (p.scope V u).card ≤ t then 1 else 2 * level p V t u
    have hchild (u : Wire n g) (hu : Stops p V t (level p V t w) u) :
        B * Multiset.card (termsAt p V t m u) ≤ B ^ exp u := by
      dsimp only [exp]
      split_ifs with hs
      · simp [termsAt_of_small hs]
      · have hlt : level p V t u < level p V t w := hu.resolve_left hs
        exact card_termsAt ht hp hV m u (by omega) (not_le.mp hs)
    simp only [termsAt, not_le.mpr hw, ↓reduceIte, Multiset.card_sum]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < B by omega)
    rw [← mul_assoc, ← sq, Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun _ => 2 * B ^ (2 * level p V t w)) fun j _ => ?_).trans ?_
    · split_ifs with he
      · rw [Multiset.card_map, show level p V t (.gate j) = level p V t w from he.2.1]
        have hsub := Program.scope_wires_subset V p j
        have hdec := fun (h : (p.lines j).op = .mul) {a b} (hab : a ≠ b) => hp.disjoint h hab
        revert hsub hdec
        generalize p.lines j = l
        obtain ⟨op, a⟩ := l
        intro hsub hdec
        cases op with
        | const _ => simp [stopTerms]
        | add =>
          rw [stopTerms, Multiset.card_sum, Finset.mul_sum]
          refine (Finset.sum_le_sum (g := fun _ => B ^ (2 * level p V t w)) fun c _ => ?_).trans
            (by simp)
          split_ifs with hs
          · rw [sq, mul_assoc]
            refine (Nat.mul_le_mul_left B (hchild (a c) hs)).trans
              ((pow_succ' B _).symm.trans_le (Nat.pow_le_pow_right (by omega) ?_))
            dsimp only [exp]
            split_ifs with hsm <;>
              simp only [Stops, level, hsm, false_or, true_or] at hs hL ⊢ <;> omega
          · simp
        | mul =>
          simp only [stopTerms]
          split_ifs with hs
          · rw [Multiset.card_map, Multiset.card_product, sq, mul_mul_mul_comm]
            have hsum : level p V t (a 0) + level p V t (a 1) ≤ level p V t w :=
              (Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right <| by
                rw [← Finset.card_union_of_disjoint
                  (Program.disjoint_scope hV (hdec rfl Fin.zero_ne_one))]
                exact Finset.card_le_card (Finset.union_subset (hsub 0) (hsub 1)))).trans_eq he.2.1
            refine ((Nat.mul_le_mul (hchild (a 0) (hs 0)) (hchild (a 1) (hs 1))).trans_eq
              (pow_add B _ _).symm).trans ((Nat.pow_le_pow_right (by omega) ?_).trans
              (Nat.le_mul_of_pos_left _ (by omega)))
            have hl0 := hs 0
            have hl1 := hs 1
            dsimp only [exp]
            split_ifs with c0 c1 c1 <;>
              simp only [Stops, level, c0, c1, false_or, true_or] at hl0 hl1 hsum hL ⊢ <;> omega
          · simp
      · simp
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
        mul_comm g 2]
      exact Nat.mul_le_mul_right _ (by omega)

/-! ### Padding and constants -/

variable (p V) in
/-- The *cover* of a term: the union of the scopes of its labels. -/
private def cover (T : Multiset (Label n g τ)) : Finset τ :=
  T.toFinset.biUnion (labelScope p V)

variable (p V) in
/-- The labels of a term with nonempty scope, padded with the variables it misses. -/
private def finalLabels [Fintype τ] (T : Multiset (Label n g τ)) : Finset (Label n g τ) :=
  (T.filter fun f => (labelScope p V f).Nonempty).toFinset ∪
    (Finset.univ \ cover p V T).image fun x => .inr (.inr x)

private theorem subset_cover {T : Multiset (Label n g τ)} {f : Label n g τ} (hf : f ∈ T) :
    labelScope p V f ⊆ cover p V T :=
  Finset.subset_biUnion_of_mem (labelScope p V) (Multiset.mem_toFinset.mpr hf)

/-- Distinct labels of a fitting term have disjoint scopes. -/
private theorem Fits.disjoint {S : Finset τ} {T : Multiset (Label n g τ)} (h : Fits p V S T)
    {f₁ f₂ : Label n g τ} (h₁ : f₁ ∈ T) (h₂ : f₂ ∈ T) (hne : f₁ ≠ f₂) :
    Disjoint (labelScope p V f₁) (labelScope p V f₂) := by
  have h := h.1
  rw [← Multiset.cons_erase h₁, Multiset.cons_bind,
    ← Multiset.cons_erase (Multiset.mem_erase_of_ne hne.symm |>.mpr h₂), Multiset.cons_bind,
    ← add_assoc, Multiset.nodup_add, Multiset.nodup_add] at h
  exact Finset.disjoint_val.mp h.1.2.2

private theorem mem_finalLabels [Fintype τ] {T : Multiset (Label n g τ)} {f : Label n g τ} :
    f ∈ finalLabels p V T ↔ (f ∈ T ∧ (labelScope p V f).Nonempty) ∨
      ∃ x ∉ cover p V T, f = .inr (.inr x) := by
  simp [finalLabels, eq_comm]

/-- The final labels have nonempty scopes of at most `t` variables. -/
private theorem finalLabels_card [Fintype τ] (ht : 0 < t) {T : Multiset (Label n g τ)}
    (hT : ∀ f ∈ T, (labelScope p V f).card ≤ t) {f : Label n g τ} (hf : f ∈ finalLabels p V T) :
    (labelScope p V f).Nonempty ∧ (labelScope p V f).card ≤ t := by
  rcases mem_finalLabels.mp hf with ⟨hf, hne⟩ | ⟨x, -, rfl⟩
  · exact ⟨hne, hT f hf⟩
  · exact ⟨Finset.singleton_nonempty x, by simpa [labelScope] using ht.nat_succ_le⟩

/-- The scopes of the final labels partition the variables. -/
private theorem finalLabels_partition [Fintype τ] {S : Finset τ} {T : Multiset (Label n g τ)}
    (hT : Fits p V S T) :
    (↑(finalLabels p V T) : Set (Label n g τ)).PairwiseDisjoint (labelScope p V) ∧
      (finalLabels p V T).biUnion (labelScope p V) = Finset.univ := by
  refine ⟨fun f₁ h₁ f₂ h₂ hne => ?_, ?_⟩
  · rcases mem_finalLabels.mp h₁ with ⟨h₁, -⟩ | ⟨x, hx, rfl⟩ <;>
      rcases mem_finalLabels.mp h₂ with ⟨h₂, -⟩ | ⟨y, hy, rfl⟩
    · exact hT.disjoint h₁ h₂ hne
    · exact Finset.disjoint_singleton_right.mpr fun h => hy (subset_cover h₁ h)
    · exact Finset.disjoint_singleton_left.mpr fun h => hx (subset_cover h₂ h)
    · exact Finset.disjoint_singleton.mpr fun h => hne (h ▸ rfl)
  · refine Finset.eq_univ_of_forall fun x => Finset.mem_biUnion.mpr ?_
    by_cases hx : x ∈ cover p V T
    · obtain ⟨f, hf, hxf⟩ := Finset.mem_biUnion.mp hx
      exact ⟨f, mem_finalLabels.mpr (Or.inl ⟨Multiset.mem_toFinset.mp hf, x, hxf⟩), hxf⟩
    · exact ⟨.inr (.inr x), mem_finalLabels.mpr (Or.inr ⟨x, hx, rfl⟩), by simp [labelScope]⟩

/-- A term is a constant times the product over its final labels: the labels of empty scope are
constants, and the padding labels are `1`. -/
private theorem prod_eq_finalLabels [Fintype τ] {S : Finset τ} {T : Multiset (Label n g τ)}
    (hT : Fits p V S T) (lab : Label n g τ → MvPolynomial τ K)
    (hvars : ∀ f, (lab f).vars ⊆ labelScope p V f) (hpad : ∀ x, lab (.inr (.inr x)) = 1) :
    (T.map lab).prod = C (((T.filter fun f => ¬(labelScope p V f).Nonempty).map
      fun f => (lab f).coeff 0).prod) * ∏ f ∈ finalLabels p V T, lab f := by
  set T₁ := T.filter fun f => (labelScope p V f).Nonempty
  have hnd : T₁.Nodup := Multiset.nodup_iff_count_le_one.mpr fun f => by
    by_contra hc
    obtain ⟨x, hx⟩ :=
      (Multiset.mem_filter.mp ((Multiset.count_pos (s := T₁) (a := f)).mp (by omega))).2
    have h2 := (by omega : 2 ≤ Multiset.count f T₁).trans
      (Multiset.count_le_of_le _ (Multiset.filter_le _ _))
    have hfT : f ∈ T := Multiset.count_pos.mp (by omega)
    have hfT' : f ∈ T.erase f := Multiset.count_pos.mp (Multiset.count_erase_self f T ▸ by omega)
    have h := hT.1
    rw [← Multiset.cons_erase hfT, Multiset.cons_bind, ← Multiset.cons_erase hfT',
      Multiset.cons_bind, Multiset.nodup_add] at h
    exact Multiset.disjoint_left.mp h.2.2 (Finset.mem_val.mpr hx)
      (Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr hx)))
  have hdisj : Disjoint T₁.toFinset ((Finset.univ \ cover p V T).image fun x => .inr (.inr x)) :=
    Finset.disjoint_left.mpr fun f hf₁ hf₂ => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf₂
      exact (Finset.mem_sdiff.mp hx).2 (subset_cover
        (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hf₁)).1 (by simp [labelScope]))
  conv_lhs => rw [← Multiset.filter_add_not (fun f => (labelScope p V f).Nonempty) T,
    Multiset.map_add, Multiset.prod_add]
  rw [finalLabels, Finset.prod_union hdisj,
    Finset.prod_eq_one (s := (Finset.univ \ cover p V T).image _) fun f hf => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hf
      exact hpad x,
    mul_one, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
    map_multiset_prod, Multiset.map_map, mul_comm]
  congr 2
  exact Multiset.map_congr rfl fun f hf => vars_eq_empty_iff_eq_C.mp
    (Finset.subset_empty.mp
      (Finset.not_nonempty_iff_eq_empty.mp (Multiset.mem_filter.mp hf).2 ▸ hvars f))

end Dictionary

open Dictionary in
/-- **The dictionary lemma.** Let the inputs of a syntactically multilinear arithmetic circuit with
`s` gates carry pairwise disjoint sets `V i` of at most `t ≥ 1` variables. There is a dictionary of
`d ≤ (n + s) (s + 1) + ν` labels `f`, where `ν` counts the variables, each with an assigned scope
`A f` of between `1` and `t` variables, and there are `L ≤ (2 s + 2) ^ (2 ⌊ν / t⌋)` sets `P ℓ` of
labels whose scopes partition the variables, with the following property. Under every
specialization of the inputs to multilinear polynomials `ρ i` in the variables `V i`, there are
polynomials `P_f` in the variables `A f` and constants `c ℓ` such that the circuit computes
`∑ ℓ, c ℓ ∏_{f ∈ P ℓ} P_f`. The labels, their scopes and the sets `P ℓ` depend only on the circuit
and on the sets `V i`, not on the ring `K` of the specialization nor on the specialization. -/
theorem Circuit.exists_dictionary [Fintype τ] (c : Circuit (arithSignature F) n 1)
    (hc : c.IsSyntacticallyMultilinear) (V : Fin n → Finset τ)
    (hV : Pairwise fun i j => Disjoint (V i) (V j)) {t : ℕ} (ht : 0 < t)
    (hVt : ∀ i, (V i).card ≤ t) :
    ∃ (d : ℕ) (A : Fin d → Finset τ) (L : ℕ) (term : Fin L → Finset (Fin d)),
      d ≤ (n + c.size) * (c.size + 1) + Fintype.card τ ∧
      L ≤ (2 * c.size + 2) ^ (2 * (Fintype.card τ / t)) ∧
      (∀ f, (A f).Nonempty ∧ (A f).card ≤ t) ∧
      (∀ ℓ, (↑(term ℓ) : Set (Fin d)).PairwiseDisjoint A ∧ (term ℓ).biUnion A = Finset.univ) ∧
      ∀ (K : Type v) [CommSemiring K] (φ : F → K) (ρ : Fin n → MvPolynomial τ K),
        (∀ i, (ρ i).vars ⊆ V i) → (∀ i, ρ i ∈ restrictDegree τ K 1) →
        ∃ (P : Fin d → MvPolynomial τ K) (coef : Fin L → K), (∀ f, (P f).vars ⊆ A f) ∧
          c.eval (arithInterpretationWith F (C ∘ φ)) ρ 0 =
            ∑ ℓ, C (coef ℓ) * ∏ f ∈ term ℓ, P f := by
  classical
  replace hc : c.program.IsDecomposableAt (· = .mul) := hc
  set p := c.program
  set out := c.outputs 0
  set M := level p V t out
  set good : Finset (Label n c.size τ) := Finset.univ.filter fun f =>
    (labelScope p V f).Nonempty ∧ (labelScope p V f).card ≤ t
  set e := good.equivFin
  obtain ⟨Tl, hTleq⟩ : ∃ Tl : List (Multiset (Label n c.size τ)),
      (Tl : Multiset _) = termsAt p V t M out := ⟨_, Multiset.coe_toList _⟩
  have hTl (ℓ : Fin Tl.length) : Tl[ℓ] ∈ termsAt p V t M out :=
    hTleq ▸ Multiset.mem_coe.mpr (List.getElem_mem _)
  have hfits (ℓ : Fin Tl.length) : Fits p V (p.scope V out) Tl[ℓ] :=
    fits_termsAt hc hV M out _ (hTl ℓ)
  have hgood (ℓ : Fin Tl.length) : ∀ f ∈ finalLabels p V Tl[ℓ], f ∈ good := fun f hf =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      finalLabels_card ht (card_labelScope_le ht M out (Or.inr le_rfl) _ (hTl ℓ)) hf⟩
  set term : Fin Tl.length → Finset (Fin good.card) := fun ℓ =>
    ((finalLabels p V Tl[ℓ]).subtype (· ∈ good)).map e.toEmbedding
  have hterm (ℓ : Fin Tl.length) {f : Fin good.card} :
      f ∈ term ℓ ↔ (e.symm f : Label n c.size τ) ∈ finalLabels p V Tl[ℓ] := by
    simp only [term, Finset.mem_map_equiv, Finset.mem_subtype]
  refine ⟨good.card, fun f => labelScope p V (e.symm f), Tl.length, term,
    (Finset.card_le_univ _).trans (le_of_eq (by simp [Fintype.card_sum, Fintype.card_prod]; ring)),
    ?_, fun f => (Finset.mem_filter.mp (e.symm f).property).2, fun ℓ => ?_,
    fun K _ φ ρ hvars hdeg => ?_⟩
  · rw [show Tl.length = Multiset.card (termsAt p V t M out) by rw [← hTleq, Multiset.coe_card]]
    have hlev : M ≤ Fintype.card τ / t := Nat.div_le_div_right (Finset.card_le_univ _)
    by_cases hs : (p.scope V out).card ≤ t
    · simpa [termsAt_of_small hs] using Nat.one_le_pow _ _ (by omega)
    · exact (Nat.le_mul_of_pos_left _ (by omega)).trans
        ((card_termsAt ht hc hV M out le_rfl (not_le.mp hs)).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
  · obtain ⟨hpd, hcov⟩ := finalLabels_partition (hfits ℓ)
    refine ⟨fun f₁ h₁ f₂ h₂ hne => hpd ((hterm ℓ).mp h₁) ((hterm ℓ).mp h₂) fun h =>
      hne (e.symm.injective (Subtype.ext h)), Finset.eq_univ_of_forall fun x => ?_⟩
    obtain ⟨f, hf, hx⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ Finset.mem_univ x)
    exact Finset.mem_biUnion.mpr ⟨e ⟨f, hgood ℓ f hf⟩, by simpa [hterm] using hf, by simpa using hx⟩
  · choose Q hQv hQz hQ using exists_prefix (φ := φ) hc hV hvars hdeg hVt
    set P := p.trace (arithInterpretationWith F (C ∘ φ)) ρ
    set lab : Label n c.size τ → MvPolynomial τ K :=
      Sum.elim P (Sum.elim (fun wj => if h : t < (p.scope V wj.1).card then Q wj.1 h wj.2 else 0)
        fun _ => 1)
    have hlabv : ∀ f, (lab f).vars ⊆ labelScope p V f
      | .inl u => (p.vars_trace_subset_and_mem_restrictDegree hc φ ρ V hV hvars hdeg u).1
      | .inr (.inl (w, j)) => by
          dsimp only [lab, Sum.elim_inr, Sum.elim_inl, labelScope]
          split_ifs with h
          · exact hQv w h j
          · simp
      | .inr (.inr _) => by simp [lab]
    refine ⟨fun f => lab (e.symm f), fun ℓ => ((Tl[ℓ].filter fun f =>
      ¬(labelScope p V f).Nonempty).map fun f => (lab f).coeff 0).prod, fun _ => hlabv _, ?_⟩
    change P out = _
    rw [← evalSum_termsAt lab P (fun _ => rfl)
        (fun w hw => ⟨fun j hj => by simp [lab, hQz w hw j hj],
          (hQ w hw).trans (Finset.sum_congr rfl fun j _ => by simp [lab, hw])⟩) M out,
      evalSum_apply, ← hTleq, Multiset.map_coe, Multiset.sum_coe, ← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [show Tl[(ℓ : ℕ)] = Tl[ℓ] from rfl, prod_eq_finalLabels (hfits ℓ) lab hlabv fun _ => rfl]
    simp only [term, Finset.prod_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
      Finset.prod_subtype_eq_prod_filter, Finset.filter_true_of_mem fun f hf => hgood ℓ f hf]

end Cslib.Circuits
