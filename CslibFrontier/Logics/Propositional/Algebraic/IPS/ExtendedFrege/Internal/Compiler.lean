/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.IPS.ExtendedFrege.Internal.DAG
import CslibFrontier.Tactic.TotalDegree
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Ring

/-!
# Shared-DAG compiler for Extended Frege and Frege proofs into `IPS_LIN`

Internal proposition, Frege-axiom, and derivation compilers (`compileEF_program`,
`compileFrege_program`, `proofCompiled_to_certificate`) backed by the declarative straight-line DAG
builder from `Internal.DAG`. `ExtendedFrege` imports this module privately so none of these
compiler invariants leak into its public API.
-/

public section

namespace Cslib.Logic.PL.IPS.ExtendedFrege.Internal

open MvPolynomial Cslib.Logic.PL Cslib.Logic.PL.Algebraic

variable {V R : Type*} [CommRing R]

/-! ### 1. Variable environment and simultaneous `truthPoly` / Booleanity DAG synthesis -/

private def EnvOK {F : List (MvPolynomial V R)} (boundDeg : Bool)
    (st : DAGState V R F.length) (ρ : V → MvPolynomial V R) (dom : Set V) : Prop :=
  ∀ u ∈ dom,
    st.Has (rename Sum.inl (ρ u)) ∧
    ∃ B : MvPolynomial (V ⊕ Fin F.length) R,
      st.Has B ∧ IPS.IsLinearInAxioms B ∧
      IPS.substAxioms F B = ρ u * (1 - ρ u) ∧
      (boundDeg = true → (ρ u).totalDegree ≤ 1 ∧ B.totalDegree ≤ 1)

private theorem envOK_mono {F : List (MvPolynomial V R)} {boundDeg : Bool}
    {s t : DAGState V R F.length} (e : s.Extends t) {ρ : V → MvPolynomial V R} {dom : Set V}
    (h : EnvOK boundDeg s ρ dom) : EnvOK boundDeg t ρ dom := by
  intro u hu
  obtain ⟨hv, B, hB, hlin, hsub, hdeg⟩ := h u hu
  exact ⟨e _ hv, B, e _ hB, hlin, hsub, hdeg⟩

private theorem maybeOneSub {m : ℕ} (st : DAGState V R m) (flip : Bool)
    {p : MvPolynomial V R} (hp : st.Has (rename Sum.inl p)) :
    ∃ st' : DAGState V R m, st.Extends st' ∧
      st'.nodes ≤ st.nodes + (if flip then 4 else 0) ∧
      st'.Has (rename Sum.inl (if flip then 1 - p else p)) := by
  cases flip with
  | false => exact ⟨st, .refl st, by simp, hp⟩
  | true =>
    obtain ⟨st', e, hn, hw⟩ := (Build.oneSub (.mem hp)).run
    exact ⟨st', e, hn, by simpa only [rename_one_sub, ↓reduceIte] using hw⟩

private def PropCompiled [DecidableEq V] (φ : CNF V) (F : List (MvPolynomial V R))
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (ψ : Proposition V) : Prop :=
  ∃ (st' : DAGState V R F.length) (dom' : Set V) (B : MvPolynomial (V ⊕ Fin F.length) R),
    st.Extends st' ∧
    st'.nodes ≤ st.nodes + 17 * ψ.size ∧
    EnvOK boundDeg st' ρ dom' ∧
    (∀ u ∈ dom', u ∈ dom ∨ u ∈ ψ.atoms) ∧
    (∀ u ∉ dom', ρ u = if u ∈ φ.vars then X u else 0) ∧
    st'.Has (rename Sum.inl (aeval ρ (ψ.truthPoly R))) ∧
    st'.Has B ∧
    IPS.IsLinearInAxioms B ∧
    IPS.substAxioms F B = aeval ρ (ψ.truthPoly R) * (1 - aeval ρ (ψ.truthPoly R)) ∧
    (boundDeg = true →
      (aeval ρ (ψ.truthPoly R)).totalDegree ≤ ψ.size ∧ B.totalDegree ≤ 2 * ψ.size)

private theorem compileProp_atom [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (henv : EnvOK boundDeg st ρ dom)
    (hunbound : ∀ u ∉ dom, ρ u = if u ∈ φ.vars then X u else 0) (v : V) :
    PropCompiled φ F boundDeg st ρ dom (.atom v) := by
  by_cases hmem : v ∈ dom
  · obtain ⟨hv, B, hB, hbl, hbs, hbd⟩ := henv v hmem
    refine ⟨st, dom, B, .refl st, by simp [Proposition.size], henv, fun _ h => Or.inl h,
      hunbound, by simpa using hv, hB, hbl, by simpa using hbs, fun hb => ?_⟩
    obtain ⟨hd1, hd2⟩ := hbd hb
    simp only [Proposition.truthPoly_atom, aeval_X, Proposition.size]
    exact ⟨hd1, hd2.trans (by omega)⟩
  · have hdom_ins : ∀ u ∈ insert v dom, u ∈ dom ∨ u ∈ (Proposition.atom v).atoms := fun u hu =>
      hu.elim (fun h => Or.inr (by simp [Proposition.atoms, h])) Or.inl
    have hub_ins : ∀ u ∉ insert v dom, ρ u = if u ∈ φ.vars then X u else 0 := fun u hu =>
      hunbound u fun h => hu (Set.mem_insert_of_mem _ h)
    by_cases hv : v ∈ φ.vars
    · have hρv : ρ v = X v := by simpa [hv] using hunbound v hmem
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hboolF v hv)
      obtain ⟨st₁, e₁, hn₁, hw₁⟩ := (Build.input (Sum.inl v)).run (st := st)
      obtain ⟨st₂, e₂, hn₂, hw₂⟩ := (Build.input (Sum.inr idx)).neg.run (st := st₁)
      have hval : st₂.Has (rename Sum.inl (ρ v)) := by simpa [hρv, rename_X] using e₂ _ hw₁
      have hbsub : IPS.substAxioms F (-X (Sum.inr idx)) = ρ v * (1 - ρ v) := by
        rw [hρv, substAxioms_neg, IPS.substAxioms_X_inr, hidx, boolAxiom]
        ring
      have hbd : (ρ v).totalDegree ≤ 1 ∧
          (-X (Sum.inr idx) : MvPolynomial (V ⊕ Fin F.length) R).totalDegree ≤ 1 :=
        ⟨by total_degree [hρv], by total_degree⟩
      refine ⟨st₂, insert v dom, -X (Sum.inr idx), e₁.trans e₂,
        (hn₂.trans (Nat.add_le_add_right hn₁ _)).trans
          (by simp [Proposition.size, Nat.add_assoc]),
        fun u hu => hu.elim
          (fun h => h ▸ ⟨hval, _, hw₂, isLinearInAxioms_neg (IPS.isLinearInAxioms_X_inr idx),
            hbsub, fun _ => hbd⟩)
          (envOK_mono (e₁.trans e₂) henv u),
        hdom_ins, hub_ins, by simpa using hval, hw₂,
        isLinearInAxioms_neg (IPS.isLinearInAxioms_X_inr idx), by simpa using hbsub, fun _ => ?_⟩
      simp only [Proposition.truthPoly_atom, aeval_X, Proposition.size]
      exact ⟨hbd.1, hbd.2.trans (by omega)⟩
    · have hρv : ρ v = 0 := by simpa [hv] using hunbound v hmem
      obtain ⟨st₁, e₁, hn₁, hw₁⟩ := (Build.const (0 : R)).run (st := st)
      have h0 : st₁.Has 0 := by simpa using hw₁
      exact ⟨st₁, insert v dom, 0, e₁,
        hn₁.trans (Nat.add_le_add_left (by simp [Proposition.size]) _),
        fun u hu => hu.elim
          (fun h => h ▸ ⟨by simpa [hρv] using h0, 0, h0, by simp,
            by simp [hρv, IPS.substAxioms], fun _ => by simp [hρv]⟩)
          (envOK_mono e₁ henv u),
        hdom_ins, hub_ins, by simpa [hρv] using h0, h0, by simp, by simp [hρv, IPS.substAxioms],
        fun _ => by simp [hρv]⟩

private theorem compileProp_bin [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    {boundDeg : Bool} {st : DAGState V R F.length} {ρ : V → MvPolynomial V R}
    {dom : Set V} {A B ψ : Proposition V} (flipA flipB flipOut : Bool)
    (hsize : ψ.size = A.size + B.size + 1) (hatoms : ψ.atoms = A.atoms ++ B.atoms)
    (htruth : ψ.truthPoly R =
      let a := if flipA then 1 - A.truthPoly R else A.truthPoly R
      let b := if flipB then 1 - B.truthPoly R else B.truthPoly R
      if flipOut then 1 - a * b else a * b)
    (hA : PropCompiled φ F boundDeg st ρ dom A)
    (hB : ∀ st₁ dom₁, EnvOK boundDeg st₁ ρ dom₁ →
      (∀ u ∉ dom₁, ρ u = if u ∈ φ.vars then X u else 0) →
      PropCompiled φ F boundDeg st₁ ρ dom₁ B) :
    PropCompiled φ F boundDeg st ρ dom ψ := by
  obtain ⟨st₁, dom₁, BA, e₁, hn₁, he₁, hd₁, hub₁, hvalA, hBA, hblinA, hbsubA, hbdA⟩ := hA
  obtain ⟨st₂, dom₂, BB, e₂, hn₂, he₂, hd₂, hub₂, hvalB, hBB, hblinB, hbsubB, hbdB⟩ :=
    hB st₁ dom₁ he₁ hub₁
  set a : MvPolynomial V R := aeval ρ (A.truthPoly R)
  set b : MvPolynomial V R := aeval ρ (B.truthPoly R)
  set a_c : MvPolynomial V R := if flipA then 1 - a else a
  set b_c : MvPolynomial V R := if flipB then 1 - b else b
  obtain ⟨st₃, e₃, hn₃, ha₀⟩ := maybeOneSub st₂ flipA (e₂ _ hvalA)
  obtain ⟨st₄, e₄, hn₄, hb₀⟩ := maybeOneSub st₃ flipB (e₃ _ hvalB)
  obtain ⟨st₅, e₅, hn₅, hprod⟩ := ((Build.mem (e₄ _ ha₀)).mul (.mem hb₀)).run
  obtain ⟨st₆, e₆, hn₆, hval⟩ := maybeOneSub st₅ flipOut (by simpa only [← map_mul] using hprod)
  let e₂₆ : st₂.Extends st₆ := ((e₃.trans e₄).trans e₅).trans e₆
  let e₄₆ : st₄.Extends st₆ := e₅.trans e₆
  let Bψ : MvPolynomial (V ⊕ Fin F.length) R :=
    (rename Sum.inl b_c * rename Sum.inl b_c) * BA + rename Sum.inl a_c * BB
  obtain ⟨st₇, e₇, hn₇, hBψ⟩ :=
    ((((Build.mem (e₄₆ _ hb₀)).mul (.mem (e₄₆ _ hb₀))).mul
      (.mem (e₂₆ _ (e₂ _ hBA)))).add
      ((Build.mem (e₄₆ _ (e₄ _ ha₀))).mul (.mem (e₂₆ _ hBB)))).run
  have hval_eq : aeval ρ (ψ.truthPoly R) = if flipOut then 1 - a_c * b_c else a_c * b_c := by
    rw [htruth]
    cases flipA <;> cases flipB <;> cases flipOut <;> simp [a, b, a_c, b_c]
  refine ⟨st₇, dom₂, Bψ, (e₁.trans e₂).trans (e₂₆.trans e₇), ?_,
    envOK_mono (e₂₆.trans e₇) he₂, fun u hu => ?_, hub₂, hval_eq ▸ e₇ _ hval, hBψ,
    by simpa only [Bψ, ← map_mul] using (hblinA.rename_inl_mul _).add (hblinB.rename_inl_mul _),
    ?_, fun hb => ?_⟩
  · cases flipA <;> cases flipB <;> cases flipOut <;>
      simp only [↓reduceIte, Bool.false_eq_true] at hn₃ hn₄ hn₆ <;> omega
  · rcases hd₂ u hu with h1 | h2
    · exact (hd₁ u h1).imp_right fun h => by simp [hatoms, h]
    · exact Or.inr (by simp [hatoms, h2])
  · rw [hval_eq]
    simp only [Bψ, ← map_mul, substAxioms_add, substAxioms_mul, substAxioms_rename_inl,
      hbsubA, hbsubB]
    cases flipA <;> cases flipB <;> cases flipOut <;>
      simp only [a_c, b_c, ↓reduceIte, Bool.false_eq_true] <;> ring
  · have ha_deg : a_c.totalDegree ≤ A.size := by cases flipA <;> total_degree [hbdA hb]
    have hb_deg : b_c.totalDegree ≤ B.size := by cases flipB <;> total_degree [hbdB hb]
    refine ⟨?_, ?_⟩
    · rw [hval_eq, hsize]
      cases flipOut <;> total_degree [ha_deg, hb_deg]
    · rw [hsize]
      total_degree [ha_deg, hb_deg, hbdA hb, hbdB hb]

private theorem compileProp [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (henv : EnvOK boundDeg st ρ dom)
    (hunbound : ∀ u ∉ dom, ρ u = if u ∈ φ.vars then X u else 0)
    (ψ : Proposition V) : PropCompiled φ F boundDeg st ρ dom ψ := by
  induction ψ generalizing st dom with
  | atom v => exact compileProp_atom hboolF boundDeg st ρ dom henv hunbound v
  | falsum =>
    obtain ⟨st₁, e₁, hn₁, hw₁⟩ := (Build.const (0 : R)).run (st := st)
    have h0 : st₁.Has 0 := by simpa using hw₁
    exact ⟨st₁, dom, 0, e₁, hn₁.trans (Nat.add_le_add_left (by simp [Proposition.size]) _),
      envOK_mono e₁ henv, fun _ h => Or.inl h, hunbound, by simpa using h0, h0, by simp,
      by simp [IPS.substAxioms], fun _ => by simp⟩
  | and A B ihA ihB =>
    exact compileProp_bin false false false rfl rfl rfl (ihA st dom henv hunbound) ihB
  | or A B ihA ihB =>
    exact compileProp_bin true true true rfl rfl rfl (ihA st dom henv hunbound) ihB
  | imp A B ihA ihB =>
    exact compileProp_bin false true true rfl rfl rfl (ihA st dom henv hunbound) ihB

/-! ### 2. Compilation of all 9 `Frege.IsAxiom` schemas -/

private theorem buildAxiomS {m : ℕ} {S : Set (MvPolynomial (V ⊕ Fin m) R)}
    {a b c : MvPolynomial V R} {ba bb bc : MvPolynomial (V ⊕ Fin m) R}
    (ha : rename Sum.inl a ∈ S) (hb : rename Sum.inl b ∈ S) (hc : rename Sum.inl c ∈ S)
    (hba : ba ∈ S) (hbb : bb ∈ S) (hbc : bc ∈ S) :
    Build S
      (rename Sum.inl ((1 - (a * b) * (1 - c)) * (1 - c) * (1 - b)) * ba +
        rename Sum.inl ((1 - c) * (1 - c)) *
          (rename Sum.inl (b * b) * ba + rename Sum.inl a * bb) +
        rename Sum.inl (a * b) * bc) 26 := by
  simp only [map_mul, map_sub, map_one]
  refine (Build.oneSub (.mem hc)).let_ (k₂ := 22) ?_
  refine ((Build.mem (Set.mem_insert_of_mem _ ha)).mul
    (.mem (Set.mem_insert_of_mem _ hb))).let_ (k₂ := 21) ?_
  let S' := insert (rename Sum.inl a * rename Sum.inl b) (insert (1 - rename Sum.inl c) S)
  have m {P} (h : P ∈ S) : P ∈ S' := by simp [S', h]
  have h1c : 1 - rename Sum.inl c ∈ S' := by simp [S']
  have hab : rename Sum.inl a * rename Sum.inl b ∈ S' := by simp [S']
  exact ((((((Build.oneSub ((Build.mem hab).mul (.mem h1c))).mul (.mem h1c)).mul
    (Build.oneSub (.mem (m hb)))).mul (.mem (m hba))).add
    (((Build.mem h1c).mul (.mem h1c)).mul
      ((((Build.mem (m hb)).mul (.mem (m hb))).mul (.mem (m hba))).add
        ((Build.mem (m ha)).mul (.mem (m hbb)))))).add
    ((Build.mem hab).mul (.mem (m hbc))))

private theorem buildAxiomOrElim {m : ℕ} {S : Set (MvPolynomial (V ⊕ Fin m) R)}
    {a b c : MvPolynomial V R} {ba bb bc : MvPolynomial (V ⊕ Fin m) R}
    (ha : rename Sum.inl a ∈ S) (hb : rename Sum.inl b ∈ S) (hc : rename Sum.inl c ∈ S)
    (hba : ba ∈ S) (hbb : bb ∈ S) (hbc : bc ∈ S) :
    Build S
      (rename Sum.inl (1 - b * (1 - c)) *
          (rename Sum.inl ((1 - c) * (1 - c)) * ba + rename Sum.inl a * bc) +
        rename Sum.inl ((1 - a * (1 - c)) * (1 - a)) *
          (rename Sum.inl ((1 - c) * (1 - c)) * bb + rename Sum.inl b * bc)) 29 := by
  simp only [map_mul, map_sub, map_one]
  refine (Build.oneSub (.mem hc)).let_ (k₂ := 25) ?_
  refine ((Build.mem (Set.mem_insert (1 - rename Sum.inl c) S)).mul
    (.mem (Set.mem_insert (1 - rename Sum.inl c) S))).let_ (k₂ := 24) ?_
  let S' :=
    insert ((1 - rename Sum.inl c) * (1 - rename Sum.inl c)) (insert (1 - rename Sum.inl c) S)
  have m {P} (h : P ∈ S) : P ∈ S' := by simp [S', h]
  have h1c : 1 - rename Sum.inl c ∈ S' := by simp [S']
  have h1c2 : (1 - rename Sum.inl c) * (1 - rename Sum.inl c) ∈ S' := by simp [S']
  exact ((Build.oneSub ((Build.mem (m hb)).mul (.mem h1c))).mul
    (((Build.mem h1c2).mul (.mem (m hba))).add ((Build.mem (m ha)).mul (.mem (m hbc))))).add
    (((Build.oneSub ((Build.mem (m ha)).mul (.mem h1c))).mul (Build.oneSub (.mem (m ha)))).mul
      (((Build.mem h1c2).mul (.mem (m hbb))).add ((Build.mem (m hb)).mul (.mem (m hbc)))))

private def AxiomCompiled [DecidableEq V] (φ : CNF V) (F : List (MvPolynomial V R))
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (ψ : Frege.Formula V) : Prop :=
  ∃ (st' : DAGState V R F.length) (dom' : Set V) (Q : MvPolynomial (V ⊕ Fin F.length) R),
    st.Extends st' ∧
    st'.nodes ≤ st.nodes + 17 * ψ.size ∧
    EnvOK boundDeg st' ρ dom' ∧
    (∀ u ∈ dom', u ∈ dom ∨ u ∈ ψ.atoms) ∧
    (∀ u ∉ dom', ρ u = if u ∈ φ.vars then X u else 0) ∧
    st'.Has Q ∧
    IPS.IsLinearInAxioms Q ∧
    IPS.substAxioms F Q = aeval ρ (ψ.falsityPoly R) ∧
    (boundDeg = true → Q.totalDegree ≤ ψ.size)

private theorem compileAxiom_binMul [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (henv : EnvOK boundDeg st ρ dom)
    (hunbound : ∀ u ∉ dom, ρ u = if u ∈ φ.vars then X u else 0)
    (A B ψ : Frege.Formula V) (negateVal : Bool)
    (hvarsA : ∀ u ∈ A.atoms, u ∈ ψ.atoms) (hvarsB : ∀ u ∈ B.atoms, u ∈ ψ.atoms)
    (hdeg : 2 * A.size + B.size ≤ ψ.size)
    (hpoly : ψ.falsityPoly R =
      cond negateVal (1 - B.truthPoly R) (B.truthPoly R) *
        (A.truthPoly R * (1 - A.truthPoly R))) :
    AxiomCompiled φ F boundDeg st ρ dom ψ := by
  have hApos := Frege.Formula.one_le_size A
  obtain ⟨st₁, dom₁, BA, e₁, hn₁, he₁, hd₁, hu₁, _, hBA, hlA, hsA, hbdA⟩ :=
    compileProp hboolF boundDeg st ρ dom henv hunbound A
  obtain ⟨st₂, dom₂, _, e₂, hn₂, he₂, hd₂, hu₂, hvB, _, _, _, hbdB⟩ :=
    compileProp hboolF boundDeg st₁ ρ dom₁ he₁ hu₁ B
  obtain ⟨st₃, e₃, hn₃, hb₀⟩ := maybeOneSub st₂ negateVal hvB
  obtain ⟨st₄, e₄, hn₄, hQ⟩ := ((Build.mem hb₀).mul (.mem (e₃ _ (e₂ _ hBA)))).run
  refine ⟨st₄, dom₂, _, (e₁.trans e₂).trans (e₃.trans e₄),
    by cases negateVal <;> simp only [↓reduceIte, Bool.false_eq_true] at hn₃ <;> omega,
    envOK_mono (e₃.trans e₄) he₂,
    fun u hu => (hd₂ u hu).elim (fun h => (hd₁ u h).imp_right (hvarsA u)) (Or.inr ∘ hvarsB u),
    hu₂, hQ, hlA.rename_inl_mul _, ?_, fun hb => ?_⟩
  · rw [substAxioms_mul, substAxioms_rename_inl, hsA, hpoly]
    cases negateVal <;> simp
  · cases negateVal <;> total_degree [hbdA hb, hbdB hb]

private theorem compileAxiom_andIntro [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (henv : EnvOK boundDeg st ρ dom)
    (hunbound : ∀ u ∉ dom, ρ u = if u ∈ φ.vars then X u else 0)
    (A B : Frege.Formula V) :
    AxiomCompiled φ F boundDeg st ρ dom
      (Frege.Formula.imp A (Frege.Formula.imp B (.and A B))) := by
  obtain ⟨st₁, dom₁, BA, e₁, hn₁, he₁, hd₁, hu₁, hvA, hBA, hlA, hsA, hbdA⟩ :=
    compileProp hboolF boundDeg st ρ dom henv hunbound A
  obtain ⟨st₂, dom₂, BB, e₂, hn₂, he₂, hd₂, hu₂, hvB, hBB, hlB, hsB, hbdB⟩ :=
    compileProp hboolF boundDeg st₁ ρ dom₁ he₁ hu₁ B
  obtain ⟨st₃, e₃, hn₃, hQ⟩ :=
    ((((Build.mem hvB).mul (.mem hvB)).mul (.mem (e₂ _ hBA))).add
      ((Build.mem (e₂ _ hvA)).mul (.mem hBB))).run
  refine ⟨st₃, dom₂, _, (e₁.trans e₂).trans e₃, ?_, envOK_mono e₃ he₂,
    fun u hu => (hd₂ u hu).elim
      (fun h => (hd₁ u h).imp_right fun h' => by simp [Proposition.atoms, h'])
      (fun h => Or.inr (by simp [Proposition.atoms, h])),
    hu₂, hQ, ?_, ?_, fun hb => by total_degree [Proposition.size, hbdA hb, hbdB hb]⟩
  · simp only [Proposition.size]
    omega
  · simpa only [← map_mul] using (hlA.rename_inl_mul _).add (hlB.rename_inl_mul _)
  · simp only [substAxioms_add, substAxioms_mul, substAxioms_rename_inl, hsA, hsB,
      Proposition.falsityPoly, Proposition.truthPoly, map_sub, map_one, map_mul]
    ring

private theorem compileAxiom_tern [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (henv : EnvOK boundDeg st ρ dom)
    (hunbound : ∀ u ∉ dom, ρ u = if u ∈ φ.vars then X u else 0)
    (A B C : Frege.Formula V) (isS : Bool) :
    AxiomCompiled φ F boundDeg st ρ dom
      (if isS then
        Frege.Formula.imp (Frege.Formula.imp A (Frege.Formula.imp B C))
          (Frege.Formula.imp (Frege.Formula.imp A B) (Frege.Formula.imp A C))
      else
        Frege.Formula.imp (Frege.Formula.imp A C)
          (Frege.Formula.imp (Frege.Formula.imp B C) (Frege.Formula.imp (.or A B) C))) := by
  obtain ⟨st₁, dom₁, BA, e₁, hn₁, he₁, hd₁, hu₁, hvA, hBA, hlA, hsA, hbdA⟩ :=
    compileProp hboolF boundDeg st ρ dom henv hunbound A
  obtain ⟨st₂, dom₂, BB, e₂, hn₂, he₂, hd₂, hu₂, hvB, hBB, hlB, hsB, hbdB⟩ :=
    compileProp hboolF boundDeg st₁ ρ dom₁ he₁ hu₁ B
  obtain ⟨st₃, dom₃, BC, e₃, hn₃, he₃, hd₃, hu₃, hvC, hBC, hlC, hsC, hbdC⟩ :=
    compileProp hboolF boundDeg st₂ ρ dom₂ he₂ hu₂ C
  have hdom : ∀ u ∈ dom₃, u ∈ dom ∨ u ∈ (if isS then
      Frege.Formula.imp (Frege.Formula.imp A (Frege.Formula.imp B C))
        (Frege.Formula.imp (Frege.Formula.imp A B) (Frege.Formula.imp A C))
    else
      Frege.Formula.imp (Frege.Formula.imp A C)
        (Frege.Formula.imp (Frege.Formula.imp B C) (Frege.Formula.imp (.or A B) C))).atoms := by
    intro u hu
    rcases hd₃ u hu with h2 | hC
    · rcases hd₂ u h2 with h1 | hB
      · exact (hd₁ u h1).imp_right fun hA => by cases isS <;> simp [Proposition.atoms, hA]
      · exact Or.inr (by cases isS <;> simp [Proposition.atoms, hB])
    · exact Or.inr (by cases isS <;> simp [Proposition.atoms, hC])
  let e₁₃ : st₁.Extends st₃ := e₂.trans e₃
  cases isS with
  | true =>
    obtain ⟨st₄, e₄, hn₄, hQ⟩ :=
      (buildAxiomS (e₁₃ _ hvA) (e₃ _ hvB) hvC (e₁₃ _ hBA) (e₃ _ hBB) hBC).run
    refine ⟨st₄, dom₃, _, (e₁.trans e₁₃).trans e₄, ?_, envOK_mono e₄ he₃, hdom, hu₃, hQ, ?_, ?_,
      fun hb => ?_⟩
    · simp only [↓reduceIte, Proposition.size]
      omega
    · exact ((hlA.rename_inl_mul _).add
        (((hlA.rename_inl_mul _).add (hlB.rename_inl_mul _)).rename_inl_mul _)).add
        (hlC.rename_inl_mul _)
    · simp only [substAxioms_add, substAxioms_mul, substAxioms_rename_inl, hsA, hsB, hsC]
      simp only [↓reduceIte, Proposition.falsityPoly, Frege.Formula.imp, Proposition.truthPoly,
        map_sub, map_one, map_mul]
      ring
    · simp only [↓reduceIte, Proposition.size]
      total_degree [hbdA hb, hbdB hb, hbdC hb]
  | false =>
    obtain ⟨st₄, e₄, hn₄, hQ⟩ :=
      (buildAxiomOrElim (e₁₃ _ hvA) (e₃ _ hvB) hvC (e₁₃ _ hBA) (e₃ _ hBB) hBC).run
    refine ⟨st₄, dom₃, _, (e₁.trans e₁₃).trans e₄, ?_, envOK_mono e₄ he₃, hdom, hu₃, hQ, ?_, ?_,
      fun hb => ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Proposition.size]
      omega
    · exact (((hlA.rename_inl_mul _).add (hlC.rename_inl_mul _)).rename_inl_mul _).add
        (((hlB.rename_inl_mul _).add (hlC.rename_inl_mul _)).rename_inl_mul _)
    · simp only [substAxioms_add, substAxioms_mul, substAxioms_rename_inl, hsA, hsB, hsC]
      simp only [Bool.false_eq_true, ↓reduceIte, Proposition.falsityPoly, Frege.Formula.imp,
        Proposition.truthPoly, map_sub, map_one, map_mul]
      ring
    · simp only [Bool.false_eq_true, ↓reduceIte, Proposition.size]
      total_degree [hbdA hb, hbdB hb, hbdC hb]

private theorem compileAxiom_dne [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (henv : EnvOK boundDeg st ρ dom)
    (hunbound : ∀ u ∉ dom, ρ u = if u ∈ φ.vars then X u else 0)
    (A : Frege.Formula V) :
    AxiomCompiled φ F boundDeg st ρ dom
      (Frege.Formula.imp (Proposition.neg (Proposition.neg A)) A) := by
  obtain ⟨st₁, dom₁, BA, e₁, hn₁, he₁, hd₁, hu₁, _, hBA, hlA, hsA, hbdA⟩ :=
    compileProp hboolF boundDeg st ρ dom henv hunbound A
  refine ⟨st₁, dom₁, BA, e₁, ?_, he₁,
    fun u hu => (hd₁ u hu).imp_right fun hA => by simp [Proposition.atoms, hA], hu₁, hBA, hlA, ?_,
    fun hb => ?_⟩
  · simp only [Proposition.size]
    omega
  · rw [hsA, Proposition.falsityPoly, Frege.Formula.imp, Proposition.truthPoly,
      Proposition.truthPoly_neg, Proposition.truthPoly_neg]
    simp only [map_sub, map_one, map_mul]
    ring
  · have hle := (hbdA hb).2
    simp only [Proposition.size]
    omega

private theorem compileAxiom [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (henv : EnvOK boundDeg st ρ dom)
    (hunbound : ∀ u ∉ dom, ρ u = if u ∈ φ.vars then X u else 0)
    {ψ : Frege.Formula V} (hax : Frege.IsAxiom ψ) :
    AxiomCompiled φ F boundDeg st ρ dom ψ := by
  refine match hax with
    | .s A B C => compileAxiom_tern hboolF boundDeg st ρ dom henv hunbound A B C true
    | .dne A => compileAxiom_dne hboolF boundDeg st ρ dom henv hunbound A
    | .andIntro A B => compileAxiom_andIntro hboolF boundDeg st ρ dom henv hunbound A B
    | .orElim A B C => compileAxiom_tern hboolF boundDeg st ρ dom henv hunbound A B C false
    | .k A B => compileAxiom_binMul hboolF boundDeg st ρ dom henv hunbound A B _ false ?_ ?_ ?_ ?_
    | .andElimL A B =>
        compileAxiom_binMul hboolF boundDeg st ρ dom henv hunbound A B _ false ?_ ?_ ?_ ?_
    | .andElimR A B =>
        compileAxiom_binMul hboolF boundDeg st ρ dom henv hunbound B A _ false ?_ ?_ ?_ ?_
    | .orIntroL A B =>
        compileAxiom_binMul hboolF boundDeg st ρ dom henv hunbound A B _ true ?_ ?_ ?_ ?_
    | .orIntroR A B =>
        compileAxiom_binMul hboolF boundDeg st ρ dom henv hunbound B A _ true ?_ ?_ ?_ ?_
  all_goals first
    | intro _ h
      simp [Proposition.atoms, h]
    | simp only [Proposition.size]
      omega
    | simp only [Proposition.falsityPoly, Proposition.truthPoly, cond]
      ring

/-! ### 3. Unified shared-DAG compilation of `EF.IsProof` and `Frege.IsProof` -/

/-- Unified compilation invariant for `EF.IsProof` (`boundDeg = false`) and `Frege.IsProof`
(`boundDeg = true`): a shared DAG extending `st₀` with at most `23 * Frege.proofSize L` added
nodes, a variable environment tracking all substituted truth polynomials `ρ`, and a linear-in-axioms
lift of every line `ψ ∈ L` (with formal degree `≤ Frege.proofSize L + baseDeg` when `boundDeg`). -/
def ProofCompiled [DecidableEq V] (boundDeg : Bool) (φ : CNF V)
    (F : List (MvPolynomial V R)) (st₀ : DAGState V R F.length) (baseDeg : ℕ)
    (L : List (Frege.Formula V)) : Prop :=
  ∃ (st : DAGState V R F.length) (ρ : V → MvPolynomial V R) (dom : Set V),
    st₀.Extends st ∧
    st.nodes ≤ st₀.nodes + 23 * Frege.proofSize L ∧
    EnvOK boundDeg st ρ dom ∧
    (∀ u ∈ φ.vars, ρ u = X u) ∧
    (∀ u ∈ dom, u ∈ φ.vars ∨ ∃ χ ∈ L, u ∈ χ.atoms) ∧
    (∀ u ∉ dom, ρ u = if u ∈ φ.vars then X u else 0) ∧
    ∀ ψ ∈ L, ∃ Q : MvPolynomial (V ⊕ Fin F.length) R,
      st.Has Q ∧
      IPS.IsLinearInAxioms Q ∧
      IPS.substAxioms F Q = aeval ρ (ψ.falsityPoly R) ∧
      (boundDeg = true → Q.totalDegree ≤ Frege.proofSize L + baseDeg)

private theorem compileStep_nil [DecidableEq V] {boundDeg : Bool} {φ : CNF V}
    {F : List (MvPolynomial V R)} (st₀ : DAGState V R F.length) (baseDeg : ℕ) :
    ProofCompiled boundDeg φ F st₀ baseDeg [] :=
  ⟨st₀, fun u => if u ∈ φ.vars then X u else 0, ∅, .refl st₀, by simp, (fun _ h => by cases h),
    (fun u hu => by simp [hu]), (fun _ h => by cases h), (fun _ _ => rfl),
    (fun _ h => by cases h)⟩

private theorem compileStep_hyp [DecidableEq V] {boundDeg : Bool} {φ : CNF V}
    {F : List (MvPolynomial V R)} {st₀ : DAGState V R F.length} {baseDeg : ℕ}
    (hclause : ClauseHandler φ F st₀ baseDeg) {L : List (Frege.Formula V)} {ψ : Frege.Formula V}
    (hψ : ψ ∈ φ.map Clause.toFormula) (ih : ProofCompiled boundDeg φ F st₀ baseDeg L) :
    ProofCompiled boundDeg φ F st₀ baseDeg (ψ :: L) := by
  obtain ⟨st, ρ, dom, e₀, hn, henv, hρφ, hdom, hub, hinv⟩ := ih
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hψ
  obtain ⟨st', Qc, ext, hnc, hQc, hlin_c, hsub_c, hdeg_c⟩ := hclause st e₀ c hc
  have hρc : aeval ρ (c.toFormula.falsityPoly R) = c.toFormula.falsityPoly R := by
    have hcongr : ∀ u ∈ c.toFormula.atoms, ρ u = X u := fun u hu => by
      obtain ⟨b, hb⟩ := Clause.mem_atoms_toFormula.1 hu
      exact hρφ u (CNF.mem_vars.2 ⟨c, hc, b, hb⟩)
    rw [Proposition.aeval_falsityPoly_congr hcongr, aeval_X_left_apply]
  have hpos := Frege.Formula.one_le_size c.toFormula
  refine ⟨st', ρ, dom, e₀.trans ext, ?_, envOK_mono ext henv, hρφ,
    fun u hu => (hdom u hu).imp_right fun ⟨χ, hχ, huχ⟩ => ⟨χ, List.mem_cons_of_mem _ hχ, huχ⟩,
    hub, fun ξ hξ => ?_⟩
  · simp only [Frege.proofSize_cons]
    omega
  · rcases List.mem_cons.1 hξ with rfl | hξ'
    · exact ⟨Qc, hQc, hlin_c, hsub_c.trans hρc.symm, fun _ => hdeg_c.trans (by omega)⟩
    · obtain ⟨Q, hQ, hlin, hsub, hdeg⟩ := hinv ξ hξ'
      exact ⟨Q, ext _ hQ, hlin, hsub, fun hb => (hdeg hb).trans (by simp [Frege.proofSize_cons])⟩

private theorem compileStep_ax [DecidableEq V] {boundDeg : Bool} {φ : CNF V}
    {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    {st₀ : DAGState V R F.length} {baseDeg : ℕ} {L : List (Frege.Formula V)} {ψ : Frege.Formula V}
    (hax : Frege.IsAxiom ψ) (ih : ProofCompiled boundDeg φ F st₀ baseDeg L) :
    ProofCompiled boundDeg φ F st₀ baseDeg (ψ :: L) := by
  obtain ⟨st, ρ, dom, e₀, hn, henv, hρφ, hdom, hub, hinv⟩ := ih
  obtain ⟨st', dom', Qw, ext, hna, henv', hdom', hub', hQw, hlin_w, hsub_w, hdeg_w⟩ :=
    compileAxiom hboolF boundDeg st ρ dom henv hub hax
  refine ⟨st', ρ, dom', e₀.trans ext, ?_, henv', hρφ,
    fun u hu => (hdom' u hu).elim
      (fun h0 => (hdom u h0).imp_right fun ⟨χ, hχ, huχ⟩ => ⟨χ, List.mem_cons_of_mem _ hχ, huχ⟩)
      (fun hψ => Or.inr ⟨ψ, List.mem_cons_self, hψ⟩),
    hub', fun ξ hξ => ?_⟩
  · simp only [Frege.proofSize_cons]
    omega
  · rcases List.mem_cons.1 hξ with rfl | hξ'
    · refine ⟨Qw, hQw, hlin_w, hsub_w, fun hb => ?_⟩
      have hle := hdeg_w hb
      simp only [Frege.proofSize_cons]
      omega
    · obtain ⟨Q, hQ, hlin, hsub, hdeg⟩ := hinv ξ hξ'
      exact ⟨Q, ext _ hQ, hlin, hsub, fun hb => (hdeg hb).trans (by simp [Frege.proofSize_cons])⟩

private theorem compileStep_mp [DecidableEq V] {boundDeg : Bool} {φ : CNF V}
    {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    {st₀ : DAGState V R F.length} {baseDeg : ℕ} {L : List (Frege.Formula V)}
    {ψ χ : Frege.Formula V} (hψ : ψ ∈ L) (himp : Frege.Formula.imp ψ χ ∈ L)
    (ih : ProofCompiled boundDeg φ F st₀ baseDeg L) :
    ProofCompiled boundDeg φ F st₀ baseDeg (χ :: L) := by
  obtain ⟨st, ρ, dom, e₀, hn, henv, hρφ, hdom, hub, hinv⟩ := ih
  obtain ⟨Q₁, hQ₁, hl₁, hs₁, hd₁⟩ := hinv ψ hψ
  obtain ⟨Q₂, hQ₂, hl₂, hs₂, hd₂⟩ := hinv (Frege.Formula.imp ψ χ) himp
  obtain ⟨st₁, dom₁, _, e₁, hn₁, henv₁, hdom₁, hub₁, hvχ, _, _, _, hbdχ⟩ :=
    compileProp hboolF boundDeg st ρ dom henv hub χ
  let Qnew : MvPolynomial (V ⊕ Fin F.length) R :=
    (1 - rename Sum.inl (aeval ρ (χ.truthPoly R))) * Q₁ + Q₂
  obtain ⟨st₂, e₂, hn₂, hQnew⟩ :=
    (((Build.oneSub (.mem hvχ)).mul (.mem (e₁ _ hQ₁))).add (.mem (e₁ _ hQ₂))).run
  have hQnew_eq : Qnew = rename Sum.inl (1 - aeval ρ (χ.truthPoly R)) * Q₁ + Q₂ := by
    dsimp only [Qnew]
    rw [rename_one_sub]
  have hlin_new : IPS.IsLinearInAxioms Qnew := hQnew_eq ▸ (hl₁.rename_inl_mul _).add hl₂
  have hsub_new : IPS.substAxioms F Qnew = aeval ρ (χ.falsityPoly R) := by
    rw [hQnew_eq, substAxioms_add, substAxioms_mul, substAxioms_rename_inl,
      hs₁, hs₂, Proposition.falsityPoly, Proposition.falsityPoly, Proposition.falsityPoly,
      Frege.Formula.imp, Proposition.truthPoly]
    simp only [map_sub, map_one, map_mul]
    ring
  have hpos := Frege.Formula.one_le_size χ
  refine ⟨st₂, ρ, dom₁, e₀.trans (e₁.trans e₂), ?_, envOK_mono e₂ henv₁, hρφ,
    fun u hu => (hdom₁ u hu).elim
      (fun h0 => (hdom u h0).imp_right fun ⟨ξ, hξ, huξ⟩ => ⟨ξ, List.mem_cons_of_mem _ hξ, huξ⟩)
      (fun hχ => Or.inr ⟨χ, List.mem_cons_self, hχ⟩),
    hub₁, fun ξ hξ => ?_⟩
  · simp only [Frege.proofSize_cons]
    omega
  · rcases List.mem_cons.1 hξ with rfl | hξ'
    · refine ⟨Qnew, hQnew, hlin_new, hsub_new, fun hb => ?_⟩
      total_degree [Frege.proofSize_cons, hbdχ hb, hd₁ hb, hd₂ hb]
    · obtain ⟨Q, hQ, hlin, hsub, hdeg⟩ := hinv ξ hξ'
      exact ⟨Q, e₂ _ (e₁ _ hQ), hlin, hsub,
        fun hb => (hdeg hb).trans (by simp [Frege.proofSize_cons])⟩

private theorem buildExt {m : ℕ} {S : Set (MvPolynomial (V ⊕ Fin m) R)}
    {t : MvPolynomial V R} {b : MvPolynomial (V ⊕ Fin m) R}
    (ht : rename Sum.inl t ∈ S) (hb : b ∈ S) :
    Build S (rename Sum.inl (2 - t * (1 - t)) * b) 11 := by
  simp only [map_sub, map_ofNat, map_mul, map_one]
  have h2 : C (1 : R) + C (1 : R) = (2 : MvPolynomial (V ⊕ Fin m) R) := by
    rw [map_one, one_add_one_eq_two]
  rw [← h2]
  refine (Build.const (1 : R)).let_ (k₂ := 10) ?_
  exact (((Build.mem (by simp)).add (.mem (by simp))).sub
    ((Build.mem (by simp [ht])).mul (Build.oneSub (.mem (by simp [ht]))))).mul
    (.mem (by simp [hb]))

private theorem compileStep_ext [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    {st₀ : DAGState V R F.length} {baseDeg : ℕ} {L : List (Frege.Formula V)}
    {v : V} {ψ : Frege.Formula V}
    (hvψ : v ∉ ψ.atoms) (hvΓ : ∀ γ ∈ φ.map Clause.toFormula, v ∉ γ.atoms)
    (hvL : ∀ χ ∈ L, v ∉ χ.atoms) (ih : ProofCompiled false φ F st₀ baseDeg L) :
    ProofCompiled false φ F st₀ baseDeg (Frege.Formula.iff (Frege.Formula.var v) ψ :: L) := by
  obtain ⟨st, ρ, dom, e₀, hn, henv, hρφ, hdom, hub, hinv⟩ := ih
  have hvφ : v ∉ φ.vars := fun h =>
    let ⟨γ, hγ, hvγ⟩ := CNF.exists_mem_atoms_map_toFormula.2 h
    hvΓ γ hγ hvγ
  obtain ⟨st₁, dom₁, Bψ, e₁, hn₁, henv₁, hdom₁, hub₁, hv_val, hBψ, hv_blin, hv_bsub, _⟩ :=
    compileProp hboolF false st ρ dom henv hub ψ
  let tψ : MvPolynomial V R := aeval ρ (ψ.truthPoly R)
  obtain ⟨st₂, e₂, hn₂, hQnew⟩ := (buildExt hv_val hBψ).run
  let ρ' : V → MvPolynomial V R := Function.update ρ v tψ
  have hv_dom₁ : v ∉ dom₁ := fun hv =>
    (hdom₁ v hv).elim (fun h0 => (hdom v h0).elim hvφ fun ⟨χ, hχ, hvχ⟩ => hvL χ hχ hvχ) hvψ
  have htψ_congr : aeval ρ' (ψ.truthPoly R) = tψ :=
    Proposition.aeval_truthPoly_congr fun u hu => by
      update_simp [ρ', fun h : u = v => hvψ (h ▸ hu)]
  have hsub_new : IPS.substAxioms F (rename Sum.inl (2 - tψ * (1 - tψ)) * Bψ) =
      aeval ρ' ((Frege.Formula.iff (Frege.Formula.var v) ψ).falsityPoly R) := by
    rw [substAxioms_mul, substAxioms_rename_inl, hv_bsub, Proposition.falsityPoly,
      Frege.Formula.iff, Frege.Formula.var]
    simp only [Proposition.truthPoly, map_sub, map_one, map_mul, aeval_X, htψ_congr,
      ρ', Function.update_self]
    ring
  refine ⟨st₂, ρ', insert v dom₁, e₀.trans (e₁.trans e₂), ?_, fun u hu => ?_,
    fun u hu => by update_simp [ρ', fun h : u = v => hvφ (h ▸ hu)] using hρφ u hu,
    fun u hu => ?_, fun u hu => ?_, fun ξ hξ => ?_⟩
  · simp only [Frege.proofSize_cons, Frege.Formula.size_iff, Proposition.size]
    omega
  · rcases hu with rfl | hu₁
    · exact ⟨by simpa [ρ'] using e₂ _ hv_val, Bψ, e₂ _ hBψ, hv_blin,
        by simpa [ρ'] using hv_bsub, fun h => by cases h⟩
    · have huv : u ≠ v := fun h => hv_dom₁ (h ▸ hu₁)
      obtain ⟨h1, B, hB, hlin, hsub, _⟩ := envOK_mono e₂ henv₁ u hu₁
      exact ⟨by simpa [ρ', huv] using h1, B, hB, hlin, by simpa [ρ', huv] using hsub,
        fun h => by cases h⟩
  · rcases hu with rfl | hu₁
    · exact Or.inr ⟨Frege.Formula.iff (Frege.Formula.var u) ψ, List.mem_cons_self,
        by simp [Frege.Formula.iff, Frege.Formula.var, Proposition.atoms]⟩
    · exact (hdom₁ u hu₁).elim
        (fun h0 => (hdom u h0).imp_right fun ⟨χ, hχ, huχ⟩ => ⟨χ, List.mem_cons_of_mem _ hχ, huχ⟩)
        (fun hψ' => Or.inr ⟨Frege.Formula.iff (Frege.Formula.var v) ψ, List.mem_cons_self,
          by simp [Frege.Formula.iff, Proposition.atoms, hψ']⟩)
  · have huv : u ≠ v := fun h => hu (h ▸ Set.mem_insert _ _)
    update_simp [ρ'] using hub₁ u fun h => hu (Set.mem_insert_of_mem _ h)
  · rcases List.mem_cons.1 hξ with rfl | hξ'
    · exact ⟨_, hQnew, hv_blin.rename_inl_mul _, hsub_new, fun h => by cases h⟩
    · obtain ⟨Q, hQ, hlin, hsub, _⟩ := hinv ξ hξ'
      refine ⟨Q, e₂ _ (e₁ _ hQ), hlin, ?_, fun h => by cases h⟩
      rw [hsub]
      exact Proposition.aeval_falsityPoly_congr fun u hu => by
        update_simp [ρ', fun h : u = v => hvL ξ hξ' (h ▸ hu)]

/-- Compile any Extended Frege derivation `EF.IsProof (φ.map Clause.toFormula) ⊥ L` into a
shared-DAG `ProofCompiled false` certificate. -/
theorem compileEF_program [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (st₀ : DAGState V R F.length) (baseDeg : ℕ) (hclause : ClauseHandler φ F st₀ baseDeg)
    {L : List (Frege.Formula V)} (hL : EF.IsProof (φ.map Clause.toFormula) ⊥ L) :
    ProofCompiled false φ F st₀ baseDeg L := by
  induction hL with
  | nil => exact compileStep_nil st₀ baseDeg
  | hyp _ hψ ih => exact compileStep_hyp hclause hψ ih
  | ax _ hax ih => exact compileStep_ax hboolF hax ih
  | mp _ hψ himp ih => exact compileStep_mp hboolF hψ himp ih
  | ext _ hvψ hvΓ _ hvL ih => exact compileStep_ext hboolF hvψ hvΓ hvL ih

/-- Compile any Frege derivation `Frege.IsProof (φ.map Clause.toFormula) L` into a shared-DAG
`ProofCompiled true` certificate with linear formal-degree tracking. -/
theorem compileFrege_program [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (st₀ : DAGState V R F.length) (baseDeg : ℕ) (hclause : ClauseHandler φ F st₀ baseDeg)
    {L : List (Frege.Formula V)} (hL : Frege.IsProof (φ.map Clause.toFormula) L) :
    ProofCompiled true φ F st₀ baseDeg L := by
  induction hL with
  | nil => exact compileStep_nil st₀ baseDeg
  | hyp _ hψ ih => exact compileStep_hyp hclause hψ ih
  | ax _ hax ih => exact compileStep_ax hboolF hax ih
  | mp _ hψ himp ih => exact compileStep_mp hboolF hψ himp ih

/-- Extract a linear-in-axioms `IPS.Certificate` from a compiled refutation containing `⊥`. -/
theorem proofCompiled_to_certificate [DecidableEq V] {boundDeg : Bool} {φ : CNF V}
    {F : List (MvPolynomial V R)} {st₀ : DAGState V R F.length} {baseDeg : ℕ}
    {L : List (Frege.Formula V)} (hcomp : ProofCompiled boundDeg φ F st₀ baseDeg L)
    (hbot : (⊥ : Frege.Formula V) ∈ L) :
    ∃ C : IPS.Certificate V R F.length,
      IPS.IsLinearRefutation F C ∧
      C.size ≤ st₀.nodes + 23 * Frege.proofSize L ∧
      (boundDeg = true → C.degree ≤ Frege.proofSize L + baseDeg) := by
  obtain ⟨st, ρ, _, _, hn, _, _, _, _, hinv⟩ := hcomp
  obtain ⟨Q, hQ, hl, hs, hd⟩ := hinv ⊥ hbot
  rw [Proposition.falsityPoly_bot, map_one] at hs
  obtain ⟨C, hC, hCs, hCd⟩ := dag_to_certificate hQ hl hs
  exact ⟨C, hC, hCs.trans_le hn, fun hb => hCd.trans_le (hd hb)⟩

end Cslib.Logic.PL.IPS.ExtendedFrege.Internal
