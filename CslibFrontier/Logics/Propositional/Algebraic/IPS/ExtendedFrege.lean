/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus
public import CslibFrontier.Logics.Propositional.Algebraic.IPS.ExtendedFrege.Arithmetization
import CslibFrontier.Logics.Propositional.Algebraic.IPS.ExtendedFrege.Internal.Compiler

/-!
# Extended Frege and Frege simulate in linear `IPS` (`EF ≤ IPS_LIN`, `Frege ≤ VP-IPS_LIN`)

Every Extended Frege (`EF`) refutation `L` of a CNF `φ` (encoded via `Clause.toFormula`) compiles
constructively along a shared straight-line arithmetic DAG into a **linear-in-axioms Ideal Proof
System (`IPS_LIN`)** refutation (`Cslib.Logic.PL.IPS.IsLinearRefutation`) over **every** commutative
ring `R` (all characteristics, including `char R = 2`), using only constants in `{0, 1, -1}` and
no PIT axioms [GrochowPitassi2018] (building on Pitassi's algebraic simulation of Frege).

1. **Proposition arithmetization (`ExtendedFrege.Arithmetization`):**
   Maps propositions to multivariate polynomials over `R` with `1 = true` and `0 = false` for
   `Proposition.truthPoly`, and `0 = true`, `1 = false` for `Proposition.falsityPoly`
   (`1 - truthPoly`). Connects `Frege/Resolution`'s `Clause.toFormula` directly to
   `Algebraic/CNF/Boolean`'s `Clause.toBoolPoly` via
   `Clause.falsityPoly_toFormula : c.toFormula.falsityPoly R = c.dedup.toBoolPoly R`.
2. **Shared-DAG linear-in-axioms compiler (`EF ≤ IPS_LIN`):**
   Maintains a variable environment storing, for each active variable `u`, both its substituted
   truth polynomial `ρ u` (with `ρ u = X u` on `φ.vars`, `ρ u = 0` on fresh non-extension atoms,
   and `ρ v = aeval ρ (ψ.truthPoly R)` on Cook–Reckhow extension atoms `v ↔ ψ`) and an
   `IsLinearInAxioms` Booleanity lift `B_u` satisfying `substAxioms F B_u = ρ u * (1 - ρ u)`.
   - Duplicate literals in `c` are reduced to `c.dedup` via
     `(1 - l.truthPoly R)^2 - (1 - l.truthPoly R) = boolAxiom l.1` in `≤ 7 * c.length^2 + 2` nodes
     (and `1` node when `c.Nodup`).
   - All 9 `Frege.IsAxiom` schemas (`k`, `s`, `dne`, `andElimL`, `andElimR`, `andIntro`,
     `orIntroL`, `orIntroR`, `orElim`), modus ponens (`(1 - b) * Q_ψ + Q_{ψ → χ}`), and extension
     axioms (`(2 - t*(1-t)) * B_ψ`, encoding `2` as `1 + 1`) preserve `IsLinearInAxioms` and add
     at most `23 * line.size` nodes per proof line.
3. **Simultaneous size-and-degree simulation for Frege (`Frege ≤ VP-IPS_LIN`):**
   Because `Frege.IsProof` has no `ext` rule, every active atom satisfies `deg(ρ u) ≤ 1` and
   `deg(B_u) ≤ 1`, so the same compiler bounds both circuit node size (`≤ 23 * Frege.proofSize L`
   for duplicate-free CNFs, `≤ 23 * Frege.proofSize L + 7 * ∑ c.length^2 + 2 * φ.length` in general)
   and formal certificate degree (`≤ Frege.proofSize L + (φ.map List.length).sum + 1`).

**Scope note:** This module proves unconditional algebraic circuit *size* simulation
(`EF ≤ IPS_LIN`) and simultaneous size-and-degree simulation (`Frege ≤ VP-IPS_LIN`) over arbitrary
commutative rings `R`. `EF.RefutableInSize` lifts `φ` into `V ⊕ ℕ` so that `EF` derivations always
have an unbounded supply of fresh extension atoms even on finite `V`, and the CNF simulation
theorems eliminate those extension atoms so the resulting `IPS_LIN` certificate uses only the
original variables `V` and axioms over `V`. Nested `EF` extensions can yield exponential formal
degree while keeping circuit size linear, so `EF` targets unrestricted-degree
`IPS.RefutableInLinearSize` rather than `IPS.RefutableInLinearSizeAndDegree`. Machine-level
`MultiTapeTM` polynomial-time compilation (`p`-simulation) and the conditional reverse direction
`IPS ≤_p EF` (requiring PIT axioms) are separate milestones.

## Main definitions

* `Cslib.Logic.PL.Proposition.truthPoly`: arithmetic truth polynomial (`1 = true`, `0 = false`).
* `Cslib.Logic.PL.Proposition.falsityPoly`: arithmetic falsity polynomial (`1 - truthPoly`).

## Main results

* `Cslib.Logic.PL.Proposition.eval_truthPoly`, `Cslib.Logic.PL.Proposition.eval_falsityPoly`:
  pointwise Boolean-cube evaluation.
* `Cslib.Logic.PL.Proposition.aeval_truthPoly_congr`,
  `Cslib.Logic.PL.Proposition.aeval_falsityPoly_congr`: dependence only on `Proposition.atoms`.
* `Cslib.Logic.PL.Clause.falsityPoly_toFormula`,
  `Cslib.Logic.PL.Clause.falsityPoly_toFormula_of_nodup`: exact equality with `Clause.toBoolPoly`.
* `Cslib.Logic.PL.IPS.exists_isLinearRefutation_of_ef`,
  `Cslib.Logic.PL.IPS.exists_isLinearRefutation_of_ef_of_nodup`: general `EF ≤ IPS_LIN` compiler
  over arbitrary `[DecidableEq V]` and `[CommRing R]`.
* `Cslib.Logic.PL.IPS.exists_isLinearRefutation_of_refutableInSize_of_nodup`,
  `Cslib.Logic.PL.IPS.exists_isLinearRefutation_of_refutableInSize`: `[Fintype V]`-free
  `EF.RefutableInSize ≤ IPS_LIN` simulations over any axiom list `F` containing `φ.toBoolPolys R`
  and `boolAxiom u` for `u ∈ φ.vars`, eliminating all `EF` extension atoms.
* `Cslib.Logic.PL.CNF.ips_refutableInLinearSize_of_ef_of_nodup`,
  `Cslib.Logic.PL.CNF.ips_refutableInLinearSize_of_ef`: CNF `EF ≤ IPS_LIN` simulations over
  `φ.toBoolPolys R ++ boolAxioms V R`, eliminating all `EF` extension atoms.
* `Cslib.Logic.PL.CNF.ips_refutableInLinearSizeAndDegree_of_frege`,
  `Cslib.Logic.PL.CNF.ips_refutableInLinearSizeAndDegree_of_frege_of_nodup`: `Frege ≤ VP-IPS_LIN`.

## References

* [J. A. Grochow, T. Pitassi, *Circuit Complexity, Proof Complexity, and Polynomial Identity
  Testing: The Ideal Proof System*][GrochowPitassi2018]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Cslib.Logic.PL.Algebraic Cslib.Logic.PL.IPS.ExtendedFrege.Internal

variable {V R : Type*} [DecidableEq V] [CommRing R]

/-- **Tight linear-size `EF ≤ IPS_LIN` compilation for duplicate-free CNFs**
[GrochowPitassi2018]: over any `[DecidableEq V]` (including infinite `V`) and any commutative ring
`R`, every `EF` refutation `L` of a duplicate-free CNF `φ` compiles into a linear-in-axioms `IPS`
refutation of any input list `F` containing `φ.toBoolPolys R` and `boolAxiom u` for `u ∈ φ.vars`,
of node size at most `23 * Frege.proofSize L` (no dependence on `|φ|` or `|V|`). -/
theorem IPS.exists_isLinearRefutation_of_ef_of_nodup {φ : CNF V}
    {F : List (MvPolynomial V R)} {L : List (Frege.Formula V)}
    (hnodup : ∀ c ∈ φ, c.Nodup)
    (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F)
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (hL : EF.IsProof (φ.map Clause.toFormula) ⊥ L) (hbot : (⊥ : Frege.Formula V) ∈ L) :
    ∃ C : IPS.Certificate V R F.length,
      IPS.IsLinearRefutation F C ∧ C.size ≤ 23 * Frege.proofSize L := by
  obtain ⟨C, hC, hCs, _⟩ := proofCompiled_to_certificate
    (compileEF_program hboolF DAGState.empty 1 (nodup_clause_handler hnodup hφF) hL) hbot
  exact ⟨C, hC, by simpa [DAGState.empty, DAGState.nodes] using hCs⟩

/-- **General `EF ≤ IPS_LIN` compilation** [GrochowPitassi2018]: over any `[DecidableEq V]` and any
commutative ring `R`, every `EF` refutation `L` of an arbitrary CNF `φ` (allowing duplicate
literals) compiles into an `IPS_LIN` refutation of node size at most
`23 * Frege.proofSize L + 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length`. -/
theorem IPS.exists_isLinearRefutation_of_ef {φ : CNF V}
    {F : List (MvPolynomial V R)} {L : List (Frege.Formula V)}
    (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F)
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (hL : EF.IsProof (φ.map Clause.toFormula) ⊥ L) (hbot : (⊥ : Frege.Formula V) ∈ L) :
    ∃ C : IPS.Certificate V R F.length,
      IPS.IsLinearRefutation F C ∧
      C.size ≤ 23 * Frege.proofSize L + 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length := by
  obtain ⟨st₀, hn₀, hcw⟩ := compileAllClauses φ hφF hboolF
  obtain ⟨C, hC, hCs, _⟩ := proofCompiled_to_certificate
    (compileEF_program hboolF st₀ ((φ.map List.length).sum + 1) (precompiled_clause_handler hcw) hL)
    hbot
  exact ⟨C, hC, by omega⟩

omit [DecidableEq V] in
private theorem relabel_toBoolPoly {W : Type*} (f : V → W) (c : Clause V) :
    (c.relabel f).toBoolPoly R = MvPolynomial.rename f (c.toBoolPoly R) := by
  induction c with
  | nil => simp [Clause.relabel]
  | cons l c ih =>
    have hlit : Literal.truthPoly R (f l.1, l.2) = MvPolynomial.rename f (l.truthPoly R) := by
      rcases l with ⟨v, b⟩
      cases b <;> simp [Literal.truthPoly]
    change Clause.toBoolPoly R ((f l.1, l.2) :: Clause.relabel f c) =
      MvPolynomial.rename f (Clause.toBoolPoly R (l :: c))
    simp only [Clause.toBoolPoly_cons, map_mul, map_sub, map_one, ih, hlit]

omit [DecidableEq V] in
private theorem isLinearInAxioms_rename_sumMap {V₁ V₂ : Type*} {n₁ n₂ : ℕ}
    (π : V₁ → V₂) (h : n₁ = n₂) {p : MvPolynomial (V₁ ⊕ Fin n₁) R}
    (hp : IPS.IsLinearInAxioms p) :
    IPS.IsLinearInAxioms (MvPolynomial.rename (Sum.map π (Fin.cast h)) p) := by
  classical
  set g : V₁ ⊕ Fin n₁ → V₂ ⊕ Fin n₂ := Sum.map π (Fin.cast h)
  intro d hd
  rw [MvPolynomial.mem_support_iff, p.as_sum, map_sum] at hd
  simp only [MvPolynomial.rename_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial] at hd
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hed : Finsupp.mapDomain g e = d := by
    by_contra hne'
    simp [Ne.symm hne'] at hne
  subst hed
  have hval (i : Fin n₂) :
      Finsupp.mapDomain g e (Sum.inr i) = e (Sum.inr (Fin.cast h.symm i)) := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    have huniq : ∀ u ∈ e.support,
        Finsupp.single (g u) (e u) (Sum.inr i) =
          if u = Sum.inr (Fin.cast h.symm i) then e u else 0 := by
      intro u _
      rw [Finsupp.single_apply]
      cases u with
      | inl x => simp [g]
      | inr j =>
        have hiff : i = Fin.cast h j ↔ j = Fin.cast h.symm i := by
          constructor <;> rintro rfl <;> exact Fin.ext rfl
        simp [g, hiff]
    rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.1 hm).symm
  simp_rw [hval]
  exact (Fintype.sum_equiv (Fin.castOrderIso h.symm).toEquiv
    (fun i => e (Sum.inr (Fin.cast h.symm i))) (fun j => e (Sum.inr j))
    fun _ => rfl).trans (hp e he)

omit [DecidableEq V] in
private theorem eliminate_ext_certificate {E : Type*} [Nonempty V]
    {F₀ : List (MvPolynomial V R)}
    {C₁ : IPS.Certificate (V ⊕ E) R (F₀.map (MvPolynomial.rename (Sum.inl : V → V ⊕ E))).length}
    (hC₁ : IPS.IsLinearRefutation (F₀.map (MvPolynomial.rename (Sum.inl : V → V ⊕ E))) C₁) :
    ∃ C : IPS.Certificate V R F₀.length, IPS.IsLinearRefutation F₀ C ∧ C.size = C₁.size := by
  let v₀ : V := Classical.arbitrary V
  let π : V ⊕ E → V := Sum.elim id fun _ => v₀
  have hlen : (F₀.map (MvPolynomial.rename (Sum.inl : V → V ⊕ E))).length = F₀.length := by simp
  let g := Sum.map π (Fin.cast hlen)
  let C : IPS.Certificate V R F₀.length := ⟨C₁.inputCount, g ∘ C₁.wireVar, C₁.circuit⟩
  have hpoly : C.poly = MvPolynomial.rename g C₁.poly := by
    simp only [IPS.Certificate.poly, C, MvPolynomial.rename_rename]
  have hlin : IPS.IsLinearInAxioms C.poly := hpoly ▸ isLinearInAxioms_rename_sumMap π hlen hC₁.2
  have haxioms : IPS.substAxioms F₀ C.poly = 1 := by
    rw [hpoly, IPS.substAxioms, MvPolynomial.aeval_rename]
    have hhom : MvPolynomial.aeval (Sum.elim X F₀.get ∘ g) =
        (MvPolynomial.rename π).comp
          (MvPolynomial.aeval (Sum.elim X (F₀.map (MvPolynomial.rename Sum.inl)).get)) := by
      apply MvPolynomial.algHom_ext
      rintro (u | i)
      · simp [g, π]
      · simp only [AlgHom.comp_apply, aeval_X, Function.comp_apply, g, Sum.map_inr,
          Sum.elim_inr, List.get_eq_getElem, List.getElem_map, Fin.val_cast, rename_rename]
        change F₀[i.val] = MvPolynomial.rename (π ∘ Sum.inl) F₀[i.val]
        have hcomp : π ∘ Sum.inl = id := rfl
        rw [hcomp, MvPolynomial.rename_id]
        rfl
    have hval := congrArg (fun φ : MvPolynomial _ R →ₐ[R] MvPolynomial V R => φ C₁.poly) hhom
    rw [hval, AlgHom.comp_apply]
    change MvPolynomial.rename π (IPS.substAxioms _ C₁.poly) = 1
    rw [hC₁.1.2, map_one]
  exact ⟨C, ⟨⟨hlin.substZero_eq_zero, haxioms⟩, hlin⟩, rfl⟩

omit [DecidableEq V] in
private theorem empty_var_refutation [IsEmpty V] {φ : CNF V} {F₀ : List (MvPolynomial V R)}
    (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F₀) (hunsat : ¬ φ.Satisfiable) :
    ∃ C : IPS.Certificate V R F₀.length, IPS.IsLinearRefutation F₀ C ∧ C.size ≤ 1 := by
  have hnil : ([] : Clause V) ∈ φ := by
    by_contra hmem
    let σ : V → Bool := fun v => IsEmpty.elim' inferInstance v
    refine hunsat ⟨σ, (CNF.eval_eq_true_iff σ φ).2 fun c hc => ?_⟩
    cases c with
    | nil => exact absurd hc hmem
    | cons l _ => exact IsEmpty.elim' inferInstance l.1
  have h1 : (1 : MvPolynomial V R) ∈ F₀ := by
    simpa [Clause.toBoolPoly_nil] using hφF [] hnil
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 h1
  obtain ⟨C, hCpoly, hCsize⟩ := (IPS.exists_certificate_iff_computedWithin
    (X (Sum.inr idx) : MvPolynomial (V ⊕ Fin F₀.length) R) 1).2
    (Cslib.Circuits.Arithmetic.computedWithin_X (Sum.inr idx))
  refine ⟨C, ⟨⟨?_, ?_⟩, ?_⟩, hCsize⟩
  · rw [hCpoly, IPS.substZero_X_inr]
  · rw [hCpoly, IPS.substAxioms_X_inr, hidx]
  · rw [hCpoly]; exact IPS.isLinearInAxioms_X_inr idx

private theorem map_relabel_toFormula_inl (φ : CNF V) :
    (φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula =
      (φ.map Clause.toFormula).map (Proposition.subst (Frege.Formula.var ∘ Sum.inl)) := by
  simp only [CNF.relabel, List.map_map]
  exact List.map_congr_left fun c _ => Clause.toFormula_relabel_of_injective Sum.inl_injective c

private theorem proofSize_pos_of_mem {α : Type*} {L : List (Frege.Formula α)}
    {ψ : Frege.Formula α} (hψ : ψ ∈ L) : 1 ≤ Frege.proofSize L := by
  induction L with
  | nil => cases hψ
  | cons χ L ih =>
    simp only [Frege.proofSize_cons]
    have := Frege.Formula.one_le_size χ
    omega

omit [DecidableEq V] in
private theorem lift_cnf_axioms_inl {φ : CNF V} {F : List (MvPolynomial V R)}
    (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F)
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F) :
    (∀ c' ∈ φ.relabel (Sum.inl : V → V ⊕ ℕ),
      c'.toBoolPoly R ∈ F.map (MvPolynomial.rename (Sum.inl : V → V ⊕ ℕ))) ∧
    (∀ u ∈ (φ.relabel (Sum.inl : V → V ⊕ ℕ)).vars,
      (boolAxiom u : MvPolynomial (V ⊕ ℕ) R) ∈
        F.map (MvPolynomial.rename (Sum.inl : V → V ⊕ ℕ))) := by
  refine ⟨fun c' hc' => ?_, fun u hu => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    rw [relabel_toBoolPoly]
    exact List.mem_map_of_mem (hφF c hc)
  · rw [CNF.vars_relabel] at hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    have hba : (boolAxiom (Sum.inl v) : MvPolynomial (V ⊕ ℕ) R) =
        MvPolynomial.rename Sum.inl (boolAxiom v) := by simp [boolAxiom]
    rw [hba]
    exact List.mem_map_of_mem (hboolF v hv)

/-- **General `[Fintype V]`-free `EF ≤ IPS_LIN` simulation for duplicate-free CNFs**
[GrochowPitassi2018]: compiles any `EF.RefutableInSize` refutation (with unbounded `V ⊕ ℕ`
extension atoms) into an `IPS_LIN` refutation over any axiom list `F` on `V` containing
`φ.toBoolPolys R` and `boolAxiom u` for `u ∈ φ.vars`, eliminating all extension atoms. -/
theorem IPS.exists_isLinearRefutation_of_refutableInSize_of_nodup {φ : CNF V}
    {F : List (MvPolynomial V R)} {s : ℕ}
    (hnodup : ∀ c ∈ φ, c.Nodup)
    (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F)
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (h : EF.RefutableInSize (φ.map Clause.toFormula) s) :
    IPS.RefutableInLinearSize F (23 * s) := by
  obtain ⟨L, hL, hbot, hs⟩ := h
  have h1s : 1 ≤ s := (proofSize_pos_of_mem hbot).trans hs
  by_cases hV : Nonempty V
  · have hL' : EF.IsProof ((φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula) ⊥ L := by
      rwa [map_relabel_toFormula_inl]
    have hnd' : ∀ c' ∈ φ.relabel (Sum.inl : V → V ⊕ ℕ), c'.Nodup := by
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      exact (hnodup c hc).map (Sum.inl_injective.prodMap Function.injective_id)
    obtain ⟨hφF₁, hboolF₁⟩ := lift_cnf_axioms_inl hφF hboolF
    obtain ⟨C₁, hC₁, hCs₁⟩ :=
      IPS.exists_isLinearRefutation_of_ef_of_nodup hnd' hφF₁ hboolF₁ hL' hbot
    obtain ⟨C, hC, hsz⟩ := eliminate_ext_certificate hC₁
    exact ⟨C, hC, hsz.le.trans (hCs₁.trans (Nat.mul_le_mul_left 23 hs))⟩
  · have : IsEmpty V := not_nonempty_iff.1 hV
    obtain ⟨C, hC, hCs⟩ := empty_var_refutation hφF (CNF.not_satisfiable_of_ef ⟨L, hL, hbot, hs⟩)
    exact ⟨C, hC, hCs.trans (by omega)⟩

/-- **General `[Fintype V]`-free `EF ≤ IPS_LIN` simulation for arbitrary CNFs**
[GrochowPitassi2018]: compiles any `EF.RefutableInSize` refutation (with unbounded `V ⊕ ℕ`
extension atoms) into an `IPS_LIN` refutation over any axiom list `F` on `V` containing
`φ.toBoolPolys R` and `boolAxiom u` for `u ∈ φ.vars`, eliminating all extension atoms. -/
theorem IPS.exists_isLinearRefutation_of_refutableInSize {φ : CNF V}
    {F : List (MvPolynomial V R)} {s : ℕ}
    (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F)
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (h : EF.RefutableInSize (φ.map Clause.toFormula) s) :
    IPS.RefutableInLinearSize F
      (23 * s + 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length) := by
  obtain ⟨L, hL, hbot, hs⟩ := h
  have h1s : 1 ≤ s := (proofSize_pos_of_mem hbot).trans hs
  by_cases hV : Nonempty V
  · have hL' : EF.IsProof ((φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula) ⊥ L := by
      rwa [map_relabel_toFormula_inl]
    obtain ⟨hφF₁, hboolF₁⟩ := lift_cnf_axioms_inl hφF hboolF
    obtain ⟨C₁, hC₁, hCs₁⟩ := IPS.exists_isLinearRefutation_of_ef hφF₁ hboolF₁ hL' hbot
    obtain ⟨C, hC, hsz⟩ := eliminate_ext_certificate hC₁
    have hlen : (φ.relabel (Sum.inl : V → V ⊕ ℕ)).length = φ.length := by simp [CNF.relabel]
    have hsq : ((φ.relabel (Sum.inl : V → V ⊕ ℕ)).map fun c => c.length ^ 2) =
        (φ.map fun c => c.length ^ 2) := by
      simp only [CNF.relabel, List.map_map]
      exact List.map_congr_left fun c _ => by simp [Clause.relabel]
    rw [hlen, hsq] at hCs₁
    exact ⟨C, hC, hsz.le.trans (hCs₁.trans
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 23 hs) _) _))⟩
  · have : IsEmpty V := not_nonempty_iff.1 hV
    obtain ⟨C, hC, hCs⟩ := empty_var_refutation hφF (CNF.not_satisfiable_of_ef ⟨L, hL, hbot, hs⟩)
    exact ⟨C, hC, hCs.trans (by omega)⟩

variable [Fintype V]

/-- **Tight linear-size `EF ≤ IPS_LIN` simulation for duplicate-free CNFs** [GrochowPitassi2018]:
node size `≤ 23 * s` over every commutative ring `R`, supporting unbounded `V ⊕ ℕ` extension atoms
in `EF.RefutableInSize` and eliminating them from the resulting `IPS_LIN` certificate over `V`. -/
theorem CNF.ips_refutableInLinearSize_of_ef_of_nodup {φ : CNF V} {s : ℕ}
    (hnodup : ∀ c ∈ φ, c.Nodup) (h : EF.RefutableInSize (φ.map Clause.toFormula) s) :
    IPS.RefutableInLinearSize (φ.toBoolPolys R ++ boolAxioms V R) (23 * s) :=
  IPS.exists_isLinearRefutation_of_refutableInSize_of_nodup hnodup
    (fun c hc => List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    (fun u _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms (R := R) u)) h

/-- **`EF ≤ IPS_LIN` CNF refutation simulation** [GrochowPitassi2018] (arbitrary CNF over finite
`V`, arbitrary commutative ring `R`, eliminating all `V ⊕ ℕ` extension atoms). -/
theorem CNF.ips_refutableInLinearSize_of_ef {φ : CNF V} {s : ℕ}
    (h : EF.RefutableInSize (φ.map Clause.toFormula) s) :
    IPS.RefutableInLinearSize (φ.toBoolPolys R ++ boolAxioms V R)
      (23 * s + 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length) :=
  IPS.exists_isLinearRefutation_of_refutableInSize
    (fun c hc => List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    (fun u _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms (R := R) u)) h

/-- **`Frege ≤ VP-IPS_LIN` for duplicate-free CNFs** [GrochowPitassi2018]: simultaneous linear
circuit size (`≤ 23 * Frege.proofSize L`) and linear formal certificate degree
(`≤ Frege.proofSize L + 1`) over every commutative ring `R`. -/
theorem CNF.ips_refutableInLinearSizeAndDegree_of_frege_of_nodup {φ : CNF V}
    {L : List (Frege.Formula V)} (hnodup : ∀ c ∈ φ, c.Nodup)
    (hL : Frege.IsProof (φ.map Clause.toFormula) L) (hbot : (⊥ : Frege.Formula V) ∈ L) :
    IPS.RefutableInLinearSizeAndDegree (φ.toBoolPolys R ++ boolAxioms V R)
      (23 * Frege.proofSize L) (Frege.proofSize L + 1) := by
  have hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ φ.toBoolPolys R ++ boolAxioms V R :=
    fun c hc => List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  have hboolF : ∀ u ∈ φ.vars,
      (boolAxiom u : MvPolynomial V R) ∈ φ.toBoolPolys R ++ boolAxioms V R :=
    fun u _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms u)
  obtain ⟨C, hC, hCs, hCd⟩ := proofCompiled_to_certificate
    (compileFrege_program hboolF DAGState.empty 1 (nodup_clause_handler hnodup hφF) hL) hbot
  exact ⟨C, hC, by simpa [DAGState.empty, DAGState.nodes] using hCs, hCd rfl⟩

/-- **`Frege ≤ VP-IPS_LIN` (general CNF)** [GrochowPitassi2018]: simultaneous polynomial size and
polynomial formal certificate degree over every commutative ring `R`. -/
theorem CNF.ips_refutableInLinearSizeAndDegree_of_frege {φ : CNF V}
    {L : List (Frege.Formula V)}
    (hL : Frege.IsProof (φ.map Clause.toFormula) L) (hbot : (⊥ : Frege.Formula V) ∈ L) :
    IPS.RefutableInLinearSizeAndDegree (φ.toBoolPolys R ++ boolAxioms V R)
      (23 * Frege.proofSize L + 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length)
      (Frege.proofSize L + (φ.map List.length).sum + 1) := by
  have hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ φ.toBoolPolys R ++ boolAxioms V R :=
    fun c hc => List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  have hboolF : ∀ u ∈ φ.vars,
      (boolAxiom u : MvPolynomial V R) ∈ φ.toBoolPolys R ++ boolAxioms V R :=
    fun u _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms u)
  obtain ⟨st₀, hn₀, hcw⟩ := compileAllClauses φ hφF hboolF
  obtain ⟨C, hC, hCs, hCd⟩ := proofCompiled_to_certificate
    (compileFrege_program hboolF st₀ ((φ.map List.length).sum + 1) (precompiled_clause_handler hcw)
      hL) hbot
  exact ⟨C, hC, by omega, hCd rfl⟩

end Cslib.Logic.PL
