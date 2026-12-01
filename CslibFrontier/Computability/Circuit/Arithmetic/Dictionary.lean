/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear
import CslibFrontier.Computability.Circuit.Program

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
    evalSum lab {{f}} = lab f := by
  simp [evalSum_apply]

omit [DecidableEq τ] in
private theorem evalSum_map_cons (lab : Label n g τ → MvPolynomial τ K) (f : Label n g τ)
    (M : Multiset (Multiset (Label n g τ))) :
    evalSum lab (M.map (Multiset.cons f)) = lab f * evalSum lab M := by
  simp only [evalSum_apply, Multiset.map_map, Function.comp_def, Multiset.map_cons,
    Multiset.prod_cons, Multiset.sum_map_mul_left]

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
    (h : ∀ u, evalSum lab (rec u) = P u) (ℓ : ℕ) (l : Line (arithSignature F) n g) :
    evalSum lab (stopTerms p V t rec ℓ l) = stopPoly p V t P ℓ l := by
  obtain ⟨op, a⟩ := l
  cases op with
  | add =>
    simp only [stopTerms, stopPoly, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp [h]
  | mul =>
    simp only [stopTerms, stopPoly]
    split_ifs <;> simp [evalSum_product, h]
  | const c => simp [stopTerms, stopPoly]

/-! ### Facts about scopes -/

variable {p V t}

/-- An eligible gate has fewer than `t` variables outside its scope. -/
private theorem card_sdiff_lt {w : Wire n g} {j : Fin g} (ht : 0 < t) (h : Eligible p V t w j) :
    (p.scope V w \ p.scope V (.gate j)).card < t := by
  obtain ⟨hsub, hlev, -⟩ := h
  rw [Finset.card_sdiff_of_subset hsub]
  have h1 := Nat.div_add_mod (p.scope V w).card t
  have h2 := Nat.div_add_mod (p.scope V (.gate j)).card t
  have h3 := Nat.mod_lt (p.scope V w).card ht
  have h4 := Finset.card_le_card hsub
  rw [hlev] at h2
  omega

/-- A large wire has positive level. -/
private theorem one_le_level {w : Wire n g} (ht : 0 < t) (h : t < (p.scope V w).card) :
    1 ≤ level p V t w :=
  (Nat.one_le_div_iff ht).2 h.le

/-- An argument on which the expansion does not stop is large, of the same level. -/
private theorem of_not_stops (k : Fin g) (s) (h : ¬Stops p V t (level p V t (.gate k))
    ((p.lines k).wires s)) :
    t < (p.scope V ((p.lines k).wires s)).card ∧
      level p V t ((p.lines k).wires s) = level p V t (.gate k) := by
  simp only [Stops, not_or, not_le, not_lt] at h
  exact ⟨h.1, le_antisymm
    (Nat.div_le_div_right (Finset.card_le_card (Program.scope_wires_subset V p k s)))
    h.2⟩

/-- Eligibility below an argument of the same level gives eligibility below the gate. -/
private theorem eligible_of_arg {k : Fin g} {s} {j : Fin g}
    (hlev : level p V t ((p.lines k).wires s) = level p V t (.gate k))
    (h : Eligible p V t ((p.lines k).wires s) j) : Eligible p V t (.gate k) j :=
  ⟨h.1.trans (Program.scope_wires_subset V p k s), h.2.1.trans hlev, h.2.2⟩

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
  have hvarsP (u : Wire n g) : (P u).vars ⊆ p.scope V u :=
    (p.vars_trace_subset_and_mem_restrictDegree hp φ ρ V hV hvars hdeg u).1
  refine p.wire_induction (fun i hi => ?_) (fun k ih hk => ?_)
  · rw [Program.scope_input] at hi
    exact absurd (hVt i) (not_le.mpr hi)
  -- The gate `k` is eligible below itself.
  have hself : Eligible p V t (.gate k) k := ⟨subset_rfl, rfl, hk⟩
  -- The prefix `1` at `k` itself.
  have hsingle (j : Fin g) : (Pi.single k 1 : Fin g → MvPolynomial τ K) j =
      if j = k then 1 else 0 := by
    simp [Pi.single_apply]
  have hone_vars : ∀ j, ((Pi.single k 1 : Fin g → MvPolynomial τ K) j).vars ⊆
      p.scope V (.gate k) \ p.scope V (.gate j) := fun j => by
    rw [hsingle]
    split_ifs <;> simp
  have hone_zero : ∀ j, ¬Eligible p V t (.gate k) j →
      (Pi.single k 1 : Fin g → MvPolynomial τ K) j = 0 := fun j hj => by
    rw [hsingle]
    split_ifs with h
    · exact absurd (h ▸ hself) hj
    · rfl
  have hone_sum : ∑ j, (Pi.single k 1 : Fin g → MvPolynomial τ K) j *
      stopPoly p V t P (level p V t (.gate j)) (p.lines j) =
        stopPoly p V t P (level p V t (.gate k)) (p.lines k) := by
    simp [hsingle]
  -- An argument on which the expansion does not stop, as a sum over the eligible gates of `k`.
  have harg (s) (hs : ¬Stops p V t (level p V t (.gate k)) ((p.lines k).wires s)) :
      ∃ Q : Fin g → MvPolynomial τ K,
        (∀ j, Eligible p V t ((p.lines k).wires s) j ∨ Q j = 0) ∧
        (∀ j, (Q j).vars ⊆ p.scope V ((p.lines k).wires s) \ p.scope V (.gate j)) ∧
        (∀ j, ¬Eligible p V t (.gate k) j → Q j = 0) ∧
        P ((p.lines k).wires s) =
          ∑ j, Q j * stopPoly p V t P (level p V t (.gate j)) (p.lines j) := by
    obtain ⟨hlarge, hlev⟩ := of_not_stops k s hs
    obtain ⟨Q, hQv, hQz, hQ⟩ := ih s hlarge
    refine ⟨Q, fun j => ?_, hQv, fun j hj => hQz j fun he => hj (eligible_of_arg hlev he), hQ⟩
    by_cases he : Eligible p V t ((p.lines k).wires s) j
    · exact Or.inl he
    · exact Or.inr (hQz j he)
  have hgate := p.trace_gate (arithInterpretationWith F (C ∘ φ)) ρ k
  have hdec := fun (h : (p.lines k).op = .mul) {a b} (hab : a ≠ b) => hp.disjoint h hab
  have hsub := Program.scope_wires_subset V p k
  have hscope := Program.scope_gate V p k
  revert harg hgate hdec hsub hone_sum hscope
  generalize p.lines k = l
  obtain ⟨op, a⟩ := l
  intro hone_sum harg hgate hdec hsub hscope
  rw [← hP] at hgate
  cases op with
  | const c =>
    rw [hscope] at hk
    simp at hk
  | add =>
    have hc (c : Fin 2) : ∃ Qc : Fin g → MvPolynomial τ K,
        (∀ j, (Qc j).vars ⊆ p.scope V (.gate k) \ p.scope V (.gate j)) ∧
        (∀ j, ¬Eligible p V t (.gate k) j → Qc j = 0) ∧
        (if Stops p V t (level p V t (.gate k)) (a c) then 0 else P (a c)) =
          ∑ j, Qc j * stopPoly p V t P (level p V t (.gate j)) (p.lines j) := by
      by_cases hs : Stops p V t (level p V t (.gate k)) (a c)
      · exact ⟨0, by simp, by simp, by simp [hs]⟩
      · obtain ⟨Q, -, hQv, hQz, hQ⟩ := harg c hs
        exact ⟨Q, fun j => (hQv j).trans (Finset.sdiff_subset_sdiff (hsub c) subset_rfl), hQz,
          by simp [hs, hQ]⟩
    choose Qc hQcv hQcz hQc using hc
    refine ⟨Pi.single k 1 + Qc 0 + Qc 1, fun j => ?_, fun j hj => ?_, ?_⟩
    · refine (vars_add_subset _ _).trans (Finset.union_subset ((vars_add_subset _ _).trans
        (Finset.union_subset (hone_vars j) (hQcv 0 j))) (hQcv 1 j))
    · simp [hone_zero j hj, hQcz 0 j hj, hQcz 1 j hj]
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hone_sum, ← hQc, hgate]
      simp only [stopPoly, Fin.sum_univ_two, arithInterpretationWith_add]
      split_ifs <;> simp [add_comm]
  | mul =>
    have hgate' : P (.gate k) = P (a 0) * P (a 1) := hgate
    by_cases hall : ∀ c, Stops p V t (level p V t (.gate k)) (a c)
    · exact ⟨Pi.single k 1, hone_vars, hone_zero, by rw [hone_sum]; simp [stopPoly, hall, hgate']⟩
    have key (c o : Fin 2) (hco : c ≠ o) (hs : ¬Stops p V t (level p V t (.gate k)) (a c))
        (hprod : P (.gate k) = P (a c) * P (a o)) : ∃ Q : Fin g → MvPolynomial τ K,
          (∀ j, (Q j).vars ⊆ p.scope V (.gate k) \ p.scope V (.gate j)) ∧
          (∀ j, ¬Eligible p V t (.gate k) j → Q j = 0) ∧
          P (.gate k) = ∑ j, Q j * stopPoly p V t P (level p V t (.gate j)) (p.lines j) := by
      obtain ⟨Q, hQe, hQv, hQz, hQ⟩ := harg c hs
      have hd : Disjoint (p.scope V (a c)) (p.scope V (a o)) :=
        Program.disjoint_scope hV (hdec rfl hco)
      refine ⟨fun j => Q j * P (a o), fun j => ?_, fun j hj => by simp [hQz j hj], ?_⟩
      · rcases hQe j with he | h0
        · refine (vars_mul _ _).trans (Finset.union_subset ((hQv j).trans
            (Finset.sdiff_subset_sdiff (hsub c) subset_rfl)) fun x hx => ?_)
          have hxo := hvarsP (a o) hx
          refine Finset.mem_sdiff.mpr ⟨hsub o hxo, fun hxj => ?_⟩
          exact Finset.disjoint_left.mp hd (he.1 hxj) hxo
        · simp [h0]
      · rw [hprod, hQ, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    obtain ⟨c, hc⟩ := not_forall.mp hall
    fin_cases c
    · exact key 0 1 (by decide) hc hgate'
    · exact key 1 0 (by decide) hc (hgate'.trans (mul_comm _ _))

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
      · rw [evalSum_map_cons, evalSum_stopTerms p V t lab _ P (evalSum_termsAt lab P hinl hpre m)]
      · simp [hz j hj]

variable (p V) in
/-- A term *fits* in `S` when the scopes of its labels are disjoint, counted with multiplicity,
and lie in `S`. -/
private def Fits (S : Finset τ) (T : Multiset (Label n g τ)) : Prop :=
  (T.bind fun f => (labelScope p V f).val).Nodup ∧ ∀ f ∈ T, labelScope p V f ⊆ S

private theorem fits_singleton (u : Wire n g) : Fits p V (p.scope V u) {.inl u} :=
  ⟨by simpa [labelScope] using (p.scope V u).nodup, by simp [labelScope]⟩

private theorem Fits.mem {S : Finset τ} {T : Multiset (Label n g τ)} (h : Fits p V S T) {x : τ}
    (hx : x ∈ T.bind fun f => (labelScope p V f).val) : x ∈ S := by
  obtain ⟨f, hf, hxf⟩ := Multiset.mem_bind.mp hx
  exact h.2 f hf hxf

private theorem Fits.add {S₁ S₂ S : Finset τ} {T₁ T₂ : Multiset (Label n g τ)}
    (h₁ : Fits p V S₁ T₁) (h₂ : Fits p V S₂ T₂) (hd : Disjoint S₁ S₂) (hS₁ : S₁ ⊆ S)
    (hS₂ : S₂ ⊆ S) : Fits p V S (T₁ + T₂) := by
  refine ⟨?_, fun f hf => ?_⟩
  · rw [Multiset.add_bind, Multiset.nodup_add]
    exact ⟨h₁.1, h₂.1, Multiset.disjoint_left.mpr fun hx₁ hx₂ =>
      Finset.disjoint_left.mp hd (h₁.mem hx₁) (h₂.mem hx₂)⟩
  · rcases Multiset.mem_add.mp hf with hf | hf
    · exact (h₁.2 f hf).trans hS₁
    · exact (h₂.2 f hf).trans hS₂

private theorem Fits.cons {S S' : Finset τ} {T : Multiset (Label n g τ)} (h : Fits p V S T)
    {f : Label n g τ} (hd : Disjoint (labelScope p V f) S) (hf : labelScope p V f ⊆ S')
    (hS : S ⊆ S') : Fits p V S' (f ::ₘ T) := by
  rw [← Multiset.singleton_add]
  refine Fits.add ⟨?_, ?_⟩ h hd hf hS
  · simpa using (labelScope p V f).nodup
  · simp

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
  | const c => simp [stopTerms] at hT
  | add =>
    simp only [stopTerms, Fin.sum_univ_two, Multiset.mem_add] at hT
    rcases hT with hT | hT <;> split_ifs at hT
    · exact ⟨(h _ T hT).1, fun f hf => ((h _ T hT).2 f hf).trans (hsub 0)⟩
    · simp at hT
    · exact ⟨(h _ T hT).1, fun f hf => ((h _ T hT).2 f hf).trans (hsub 1)⟩
    · simp at hT
  | mul =>
    simp only [stopTerms] at hT
    split_ifs at hT
    · obtain ⟨⟨T₀, T₁⟩, hx, rfl⟩ := Multiset.mem_map.mp hT
      rw [Multiset.mem_product] at hx
      exact (h _ _ hx.1).add (h _ _ hx.2)
        (Program.disjoint_scope hV (hdec rfl (show (0 : Fin 2) ≠ 1 by decide)))
        (hsub 0) (hsub 1)
    · simp at hT

/-- The labels of a stopped part satisfy a property satisfied by the labels of the terms of every
argument on which the expansion stops. -/
private theorem forall_mem_stopTerms {rec : Wire n g → Multiset (Multiset (Label n g τ))}
    {ℓ : ℕ} {Pr : Label n g τ → Prop} (h : ∀ u, Stops p V t ℓ u → ∀ T ∈ rec u, ∀ f ∈ T, Pr f)
    (l : Line (arithSignature F) n g) : ∀ T ∈ stopTerms p V t rec ℓ l, ∀ f ∈ T, Pr f := by
  intro T hT f hf
  obtain ⟨op, a⟩ := l
  cases op with
  | const c => simp [stopTerms] at hT
  | add =>
    simp only [stopTerms, Fin.sum_univ_two, Multiset.mem_add] at hT
    rcases hT with hT | hT <;> split_ifs at hT with hs
    · exact h _ hs T hT f hf
    · simp at hT
    · exact h _ hs T hT f hf
    · simp at hT
  | mul =>
    simp only [stopTerms] at hT
    split_ifs at hT with hs
    · obtain ⟨⟨T₀, T₁⟩, hx, rfl⟩ := Multiset.mem_map.mp hT
      rw [Multiset.mem_product] at hx
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact h _ (hs 0) _ hx.1 f hf
      · exact h _ (hs 1) _ hx.2 f hf
    · simp at hT

/-- The terms of an expansion fit in the scope of its wire. -/
private theorem fits_termsAt (hp : p.IsDecomposableAt (· = .mul))
    (hV : Pairwise fun i j => Disjoint (V i) (V j)) :
    ∀ m w, ∀ T ∈ termsAt p V t m w, Fits p V (p.scope V w) T
  | 0, w, T, hT => by
    rw [termsAt, Multiset.mem_singleton] at hT
    exact hT ▸ fits_singleton w
  | m + 1, w, T, hT => by
    rw [termsAt] at hT
    split_ifs at hT with hw
    · rw [Multiset.mem_singleton] at hT
      exact hT ▸ fits_singleton w
    · obtain ⟨j, -, hj⟩ := Multiset.mem_sum.mp hT
      split_ifs at hj with he
      · obtain ⟨T', hT', rfl⟩ := Multiset.mem_map.mp hj
        refine (fits_stopTerms hp hV (fits_termsAt hp hV m) _ j T' hT').cons ?_ ?_ he.1
        · exact Finset.sdiff_disjoint
        · exact Finset.sdiff_subset
      · simp at hj

/-- With enough rounds, every label of an expansion has at most `t` variables. -/
private theorem card_labelScope_le (ht : 0 < t) :
    ∀ m w, ((p.scope V w).card ≤ t ∨ level p V t w ≤ m) →
      ∀ T ∈ termsAt p V t m w, ∀ f ∈ T, (labelScope p V f).card ≤ t
  | 0, w, hw, T, hT, f, hf => by
    rw [termsAt, Multiset.mem_singleton] at hT
    subst hT
    rw [Multiset.mem_singleton] at hf
    subst hf
    rcases hw with hw | hw
    · exact hw
    · have := Nat.div_eq_zero_iff.mp (Nat.le_zero.mp hw)
      simp only [labelScope]
      omega
  | m + 1, w, hw, T, hT, f, hf => by
    rw [termsAt] at hT
    split_ifs at hT with hs
    · rw [Multiset.mem_singleton] at hT
      subst hT
      rw [Multiset.mem_singleton] at hf
      subst hf
      exact hs
    · have hlev : level p V t w ≤ m + 1 := hw.resolve_left hs
      obtain ⟨j, -, hj⟩ := Multiset.mem_sum.mp hT
      split_ifs at hj with he
      · obtain ⟨T', hT', rfl⟩ := Multiset.mem_map.mp hj
        rcases Multiset.mem_cons.mp hf with rfl | hf
        · exact (card_sdiff_lt ht he).le
        · refine forall_mem_stopTerms (Pr := fun f => (labelScope p V f).card ≤ t)
            (fun u hu T hT f hf => ?_) _ T' hT' f hf
          refine card_labelScope_le ht m u ?_ T hT f hf
          rcases hu with hu | hu
          · exact Or.inl hu
          · right
            have : level p V t (.gate j) = level p V t w := he.2.1
            simp only [level] at this hlev hu ⊢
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
    set B := 2 * g + 2 with hB
    have hB1 : 1 ≤ B := by omega
    have hL := one_le_level ht hw
    -- An argument on which the expansion of a gate of the level of `w` stops.
    have hchild (u : Wire n g) (hu : Stops p V t (level p V t w) u) :
        B * Multiset.card (termsAt p V t m u) ≤
          B ^ (if (p.scope V u).card ≤ t then 1 else 2 * level p V t u) ∧
        (t < (p.scope V u).card → level p V t u < level p V t w) := by
      by_cases hs : (p.scope V u).card ≤ t
      · simp only [termsAt_of_small hs, hs, ↓reduceIte]
        exact ⟨by simp, fun h => absurd hs (not_le.mpr h)⟩
      · simp only [hs, ↓reduceIte]
        have hlt : level p V t u < level p V t w := hu.resolve_left hs
        exact ⟨card_termsAt ht hp hV m u (by omega) (not_le.mp hs), fun _ => hlt⟩
    -- The stopped part of an eligible gate.
    have hstop (j : Fin g) (he : Eligible p V t w j) :
        B ^ 2 * Multiset.card
          (stopTerms p V t (termsAt p V t m) (level p V t (.gate j)) (p.lines j)) ≤
            2 * B ^ (2 * level p V t w) := by
      have hlj : level p V t (.gate j) = level p V t w := he.2.1
      have hsub := Program.scope_wires_subset V p j
      have hdec := fun (h : (p.lines j).op = .mul) {a b} (hab : a ≠ b) => hp.disjoint h hab
      rw [hlj]
      revert hsub hdec
      generalize p.lines j = l
      obtain ⟨op, a⟩ := l
      intro hsub hdec
      cases op with
      | const c => simp [stopTerms]
      | add =>
        have h1 (c : Fin 2) : B ^ 2 * Multiset.card
            (if Stops p V t (level p V t w) (a c) then termsAt p V t m (a c) else 0) ≤
              B ^ (2 * level p V t w) := by
          split_ifs with hs
          · obtain ⟨h, hl⟩ := hchild (a c) hs
            split_ifs at h with hsm
            · calc B ^ 2 * Multiset.card (termsAt p V t m (a c))
                  = B * (B * Multiset.card (termsAt p V t m (a c))) := by ring
                _ ≤ B * B ^ 1 := Nat.mul_le_mul_left _ h
                _ = B ^ 2 := by ring
                _ ≤ B ^ (2 * level p V t w) := Nat.pow_le_pow_right hB1 (by omega)
            · have := hl (not_le.mp hsm)
              calc B ^ 2 * Multiset.card (termsAt p V t m (a c))
                  = B * (B * Multiset.card (termsAt p V t m (a c))) := by ring
                _ ≤ B * B ^ (2 * level p V t (a c)) := Nat.mul_le_mul_left _ h
                _ = B ^ (2 * level p V t (a c) + 1) := by ring
                _ ≤ B ^ (2 * level p V t w) := Nat.pow_le_pow_right hB1 (by omega)
          · simp
        simp only [stopTerms, Fin.sum_univ_two, Multiset.card_add, mul_add]
        have := h1 0
        have := h1 1
        omega
      | mul =>
        simp only [stopTerms]
        split_ifs with hs
        · rw [Multiset.card_map, Multiset.card_product]
          obtain ⟨h0, hl0⟩ := hchild (a 0) (hs 0)
          obtain ⟨h1, hl1⟩ := hchild (a 1) (hs 1)
          have hd := Program.disjoint_scope hV (hdec rfl (show (0 : Fin 2) ≠ 1 by decide))
          have hcard : (p.scope V (a 0)).card + (p.scope V (a 1)).card ≤
              (p.scope V (.gate j)).card := by
            rw [← Finset.card_union_of_disjoint hd]
            exact Finset.card_le_card (Finset.union_subset (hsub 0) (hsub 1))
          have hsum : level p V t (a 0) + level p V t (a 1) ≤ level p V t w := by
            rw [← hlj]
            exact Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right hcard)
          have hexp : (if (p.scope V (a 0)).card ≤ t then 1 else 2 * level p V t (a 0)) +
              (if (p.scope V (a 1)).card ≤ t then 1 else 2 * level p V t (a 1)) ≤
                2 * level p V t w := by
            split_ifs with hs0 hs1 hs1
            · omega
            · have := hl1 (by omega)
              omega
            · have := hl0 (by omega)
              omega
            · omega
          calc B ^ 2 * (Multiset.card (termsAt p V t m (a 0)) *
                Multiset.card (termsAt p V t m (a 1)))
              = (B * Multiset.card (termsAt p V t m (a 0))) *
                  (B * Multiset.card (termsAt p V t m (a 1))) := by ring
            _ ≤ _ * _ := Nat.mul_le_mul h0 h1
            _ = _ := (pow_add _ _ _).symm
            _ ≤ B ^ (2 * level p V t w) := Nat.pow_le_pow_right hB1 hexp
            _ ≤ 2 * B ^ (2 * level p V t w) := by omega
        · simp
    -- Sum over the gates.
    simp only [termsAt, not_le.mpr hw, ↓reduceIte]
    rw [Multiset.card_sum]
    have hsum : B ^ 2 * ∑ j : Fin g, Multiset.card (if Eligible p V t w j then
        (stopTerms p V t (termsAt p V t m) (level p V t (.gate j)) (p.lines j)).map
          (Multiset.cons (.inr (.inl (w, j)))) else 0) ≤ g * (2 * B ^ (2 * level p V t w)) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _j : Fin g, 2 * B ^ (2 * level p V t w) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with he
            · rw [Multiset.card_map]
              exact hstop j he
            · simp
        _ = g * (2 * B ^ (2 * level p V t w)) := by simp
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < B by omega)
    calc B * (B * _) = B ^ 2 * _ := by ring
      _ ≤ g * (2 * B ^ (2 * level p V t w)) := hsum
      _ = (2 * g) * B ^ (2 * level p V t w) := by ring
      _ ≤ B * B ^ (2 * level p V t w) := Nat.mul_le_mul_right _ (by omega)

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
  · simp [labelScope]
    omega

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
  set T₀ := T.filter fun f => ¬(labelScope p V f).Nonempty
  -- The labels of nonempty scope appear once.
  have hnd : T₁.Nodup := by
    refine Multiset.nodup_iff_count_le_one.mpr fun f => ?_
    by_contra hc
    have hf : f ∈ T₁ := Multiset.count_pos.mp (by omega)
    obtain ⟨x, hx⟩ := (Multiset.mem_filter.mp hf).2
    have hcT : 2 ≤ Multiset.count f T :=
      (by omega : 2 ≤ Multiset.count f T₁).trans
        (Multiset.count_le_of_le _ (Multiset.filter_le _ _))
    have hfT : f ∈ T := Multiset.count_pos.mp (by omega)
    have hfT' : f ∈ T.erase f := Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
    have h := hT.1
    rw [← Multiset.cons_erase hfT, Multiset.cons_bind, ← Multiset.cons_erase hfT',
      Multiset.cons_bind, Multiset.nodup_add] at h
    have hd := Multiset.disjoint_left.mp h.2.2 (Finset.mem_val.mpr hx)
    exact hd (Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr hx)))
  have hT₀ : (T₀.map lab).prod = C ((T₀.map fun f => (lab f).coeff 0).prod) := by
    rw [map_multiset_prod, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun f hf => ?_)
    have h0 := (Multiset.mem_filter.mp hf).2
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    exact vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp (h0 ▸ hvars f))
  have hdisj : Disjoint T₁.toFinset ((Finset.univ \ cover p V T).image
      fun x => (.inr (.inr x) : Label n g τ)) := by
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf₂
    have hf := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hf₁)).1
    exact (Finset.mem_sdiff.mp hx).2 (subset_cover hf (by simp [labelScope]))
  have hsplit : (T.map lab).prod = (T₁.map lab).prod * (T₀.map lab).prod := by
    rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
  have hpad1 : ∏ f ∈ (Finset.univ \ cover p V T).image
      (fun x => (.inr (.inr x) : Label n g τ)), lab f = 1 :=
    Finset.prod_eq_one fun f hf => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hf
      exact hpad x
  rw [hsplit, finalLabels, Finset.prod_union hdisj, hpad1, mul_one, Finset.prod_eq_multiset_prod,
    Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
  rw [hT₀, mul_comm]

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
  have hsmall (ℓ : Fin Tl.length) : ∀ f ∈ Tl[ℓ], (labelScope p V f).card ≤ t :=
    card_labelScope_le ht M out (Or.inr le_rfl) _ (hTl ℓ)
  have hgood (ℓ : Fin Tl.length) : ∀ f ∈ finalLabels p V Tl[ℓ], f ∈ good := fun f hf =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, finalLabels_card ht (hsmall ℓ) hf⟩
  set term : Fin Tl.length → Finset (Fin good.card) := fun ℓ =>
    ((finalLabels p V Tl[ℓ]).subtype (· ∈ good)).map e.toEmbedding
  -- The scopes of the labels of a term, before and after the renaming.
  have hterm (ℓ : Fin Tl.length) {f : Fin good.card} :
      f ∈ term ℓ ↔ (e.symm f : Label n c.size τ) ∈ finalLabels p V Tl[ℓ] := by
    simp only [term, Finset.mem_map_equiv, Finset.mem_subtype]
  refine ⟨good.card, fun f => labelScope p V (e.symm f), Tl.length, term, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Finset.card_le_univ _).trans (le_of_eq ?_)
    simp [Fintype.card_sum, Fintype.card_prod]
    ring
  · rw [show Tl.length = Multiset.card (termsAt p V t M out) by rw [← hTleq, Multiset.coe_card]]
    have hlev : M ≤ Fintype.card τ / t :=
      Nat.div_le_div_right (Finset.card_le_univ _)
    by_cases hs : (p.scope V out).card ≤ t
    · rw [termsAt_of_small hs]
      simpa using Nat.one_le_pow _ _ (by omega)
    · have h := card_termsAt ht hc hV M out le_rfl (not_le.mp hs)
      refine (Nat.le_of_mul_le_mul_left (h.trans ?_) (show 0 < 2 * c.size + 2 by omega) :
        _ ≤ (2 * c.size + 2) ^ (2 * (Fintype.card τ / t) - 1)).trans ?_
      · have := one_le_level ht (not_le.mp hs)
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
  · intro f
    exact (Finset.mem_filter.mp (e.symm f).property).2
  · intro ℓ
    obtain ⟨hpd, hcov⟩ := finalLabels_partition (hfits ℓ)
    refine ⟨fun f₁ h₁ f₂ h₂ hne => hpd ((hterm ℓ).mp h₁) ((hterm ℓ).mp h₂) fun h =>
      hne (e.symm.injective (Subtype.ext h)), ?_⟩
    rw [← hcov]
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨f, hf, hx⟩
      exact ⟨_, (hterm ℓ).mp hf, hx⟩
    · rintro ⟨f, hf, hx⟩
      exact ⟨e ⟨f, hgood ℓ f hf⟩, (hterm ℓ).mpr (by simpa using hf), by simpa using hx⟩
  · intro K _ φ ρ hvars hdeg
    choose Q hQv hQz hQ using exists_prefix (φ := φ) hc hV hvars hdeg hVt
    set P := p.trace (arithInterpretationWith F (C ∘ φ)) ρ with hP
    have hvarsP (u : Wire n c.size) : (P u).vars ⊆ p.scope V u :=
      (p.vars_trace_subset_and_mem_restrictDegree hc φ ρ V hV hvars hdeg u).1
    set lab : Label n c.size τ → MvPolynomial τ K :=
      Sum.elim P (Sum.elim (fun wj => if h : t < (p.scope V wj.1).card then Q wj.1 h wj.2 else 0)
        fun _ => 1) with hlab
    have hlabv (f : Label n c.size τ) : (lab f).vars ⊆ labelScope p V f := by
      rcases f with u | ⟨w, j⟩ | x
      · exact hvarsP u
      · simp only [lab, Sum.elim_inr, Sum.elim_inl, labelScope]
        split_ifs with h
        · exact hQv w h j
        · simp
      · simp [lab]
    have hsum := evalSum_termsAt lab P (fun u => rfl) (fun w hw => ⟨fun j hj => by
      simp [lab, hQz w hw j hj], by
        rw [hQ w hw]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [lab, Sum.elim_inr, Sum.elim_inl, hw, ↓reduceDIte]⟩) M out
    refine ⟨fun f => lab (e.symm f), fun ℓ => ((Tl[ℓ].filter fun f =>
      ¬(labelScope p V f).Nonempty).map fun f => (lab f).coeff 0).prod,
      fun f => hlabv _, ?_⟩
    change P out = _
    rw [← hsum, evalSum_apply, ← hTleq, Multiset.map_coe, Multiset.sum_coe,
      ← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [show Tl[(ℓ : ℕ)] = Tl[ℓ] from rfl, prod_eq_finalLabels (hfits ℓ) lab hlabv fun _ => rfl]
    congr 1
    simp only [term, Finset.prod_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rw [Finset.prod_subtype_eq_prod_filter, Finset.filter_true_of_mem fun f hf => hgood ℓ f hf]

end Cslib.Circuits
