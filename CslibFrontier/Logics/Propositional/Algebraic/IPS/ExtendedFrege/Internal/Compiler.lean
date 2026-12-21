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

private theorem Build.mono {m : ℕ} {S T : Set (MvPolynomial (V ⊕ Fin m) R)} (hST : S ⊆ T)
    {P : MvPolynomial (V ⊕ Fin m) R} {k : ℕ} (h : Build S P k) : Build T P k :=
  match h with
  | .mem hp => .mem (hST hp)
  | .input u => .input u
  | .const a => .const a
  | .add h₁ h₂ => (h₁.mono hST).add (h₂.mono hST)
  | .mul h₁ h₂ => (h₁.mono hST).mul (h₂.mono hST)
  | .let_ h₁ h₂ =>
    (h₁.mono hST).let_
      (h₂.mono fun _ (h : _ ∈ insert _ S) => h.elim Or.inl fun hx => Or.inr (hST hx))

private structure PureB {m : ℕ} (st : DAGState V R m) (boundDeg : Bool)
    (p : MvPolynomial V R) (k d : ℕ) where
  build : Build {Q | st.Has Q} (rename Sum.inl p) k
  deg : boundDeg = true → p.totalDegree ≤ d

private theorem PureB.mono {m : ℕ} {s t : DAGState V R m} {boundDeg : Bool}
    {p : MvPolynomial V R} {k d : ℕ} (e : s.Extends t) (a : PureB s boundDeg p k d) :
    PureB t boundDeg p k d :=
  ⟨a.build.mono fun _ => e _, a.deg⟩

private theorem PureB.oneSub {m : ℕ} {st : DAGState V R m} {boundDeg : Bool}
    {p : MvPolynomial V R} {k d : ℕ} (a : PureB st boundDeg p k d) :
    PureB st boundDeg (1 - p) (k + 4) d :=
  ⟨rename_one_sub p ▸ Build.oneSub a.build, fun h => by total_degree [a.deg h]⟩

private theorem PureB.mul {m : ℕ} {st : DAGState V R m} {boundDeg : Bool}
    {p q : MvPolynomial V R} {kp kq dp dq : ℕ}
    (a : PureB st boundDeg p kp dp) (b : PureB st boundDeg q kq dq) :
    PureB st boundDeg (p * q) (kp + kq + 1) (dp + dq) :=
  ⟨(map_mul (rename Sum.inl) p q).symm ▸ a.build.mul b.build,
    fun h => by total_degree [a.deg h, b.deg h]⟩

private structure LinB (F : List (MvPolynomial V R)) (st : DAGState V R F.length)
    (boundDeg : Bool) (v : MvPolynomial V R) (k d : ℕ) where
  poly : MvPolynomial (V ⊕ Fin F.length) R
  build : Build {Q | st.Has Q} poly k
  lin : IPS.IsLinearInAxioms poly
  subst : IPS.substAxioms F poly = v
  deg : boundDeg = true → poly.totalDegree ≤ d

private noncomputable def LinB.mono {F : List (MvPolynomial V R)} {s t : DAGState V R F.length}
    {boundDeg : Bool} {v : MvPolynomial V R} {k d : ℕ} (e : s.Extends t)
    (a : LinB F s boundDeg v k d) : LinB F t boundDeg v k d :=
  ⟨a.poly, a.build.mono fun _ => e _, a.lin, a.subst, a.deg⟩

private noncomputable def PureB.mulLin {F : List (MvPolynomial V R)} {st : DAGState V R F.length}
    {boundDeg : Bool} {p v : MvPolynomial V R} {kp kv dp dv : ℕ}
    (a : PureB st boundDeg p kp dp) (b : LinB F st boundDeg v kv dv) :
    LinB F st boundDeg (p * v) (kp + kv + 1) (dp + dv) :=
  ⟨rename Sum.inl p * b.poly, a.build.mul b.build, b.lin.rename_inl_mul p,
    by rw [substAxioms_mul, substAxioms_rename_inl, b.subst],
    fun h => by total_degree [a.deg h, b.deg h]⟩

private noncomputable def LinB.add {F : List (MvPolynomial V R)} {st : DAGState V R F.length}
    {boundDeg : Bool} {v₁ v₂ : MvPolynomial V R} {k₁ k₂ d₁ d₂ : ℕ}
    (a : LinB F st boundDeg v₁ k₁ d₁) (b : LinB F st boundDeg v₂ k₂ d₂) :
    LinB F st boundDeg (v₁ + v₂) (k₁ + k₂ + 1) (max d₁ d₂) :=
  ⟨a.poly + b.poly, a.build.add b.build, a.lin.add b.lin,
    by rw [substAxioms_add, a.subst, b.subst],
    fun h => by total_degree [a.deg h, b.deg h]⟩

private def EnvOK {F : List (MvPolynomial V R)} (boundDeg : Bool)
    (st : DAGState V R F.length) (ρ : V → MvPolynomial V R) (dom : Set V) : Prop :=
  ∀ u ∈ dom,
    PureB st boundDeg (ρ u) 0 1 ∧ Nonempty (LinB F st boundDeg (ρ u * (1 - ρ u)) 0 1)

private theorem envOK_mono {F : List (MvPolynomial V R)} {boundDeg : Bool}
    {s t : DAGState V R F.length} (e : s.Extends t) {ρ : V → MvPolynomial V R} {dom : Set V}
    (h : EnvOK boundDeg s ρ dom) : EnvOK boundDeg t ρ dom := fun u hu =>
  let ⟨hp, ⟨hl⟩⟩ := h u hu
  ⟨hp.mono e, ⟨hl.mono e⟩⟩

private theorem dom_step {dom dom₁ dom₂ : Set V} {S₁ S₂ T : List V}
    (h₁ : ∀ u ∈ dom₁, u ∈ dom ∨ u ∈ S₁) (h₂ : ∀ u ∈ dom₂, u ∈ dom₁ ∨ u ∈ S₂)
    (hS₁ : ∀ u ∈ S₁, u ∈ T) (hS₂ : ∀ u ∈ S₂, u ∈ T) :
    ∀ u ∈ dom₂, u ∈ dom ∨ u ∈ T := fun u hu =>
  (h₂ u hu).elim (fun h => (h₁ u h).imp_right (hS₁ u)) (Or.inr ∘ hS₂ u)

private theorem maybeOneSub {m : ℕ} {st : DAGState V R m} {boundDeg : Bool}
    {p : MvPolynomial V R} {k d : ℕ} (flip : Bool) (hp : PureB st boundDeg p k d) :
    ∃ st' : DAGState V R m, st.Extends st' ∧ st'.nodes ≤ st.nodes + k + 4 ∧
      PureB st' boundDeg (if flip then 1 - p else p) 0 d :=
  match flip with
  | false => hp.build.run.elim fun st' ⟨e, hn, hw⟩ => ⟨st', e, by omega, ⟨.mem hw, hp.deg⟩⟩
  | true =>
    hp.oneSub.build.run.elim fun st' ⟨e, hn, hw⟩ => ⟨st', e, by omega, ⟨.mem hw, hp.oneSub.deg⟩⟩

private def PropCompiled [DecidableEq V] (φ : CNF V) (F : List (MvPolynomial V R))
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (ψ : Proposition V) : Prop :=
  ∃ (st' : DAGState V R F.length) (dom' : Set V),
    st.Extends st' ∧
    st'.nodes ≤ st.nodes + 17 * ψ.size ∧
    EnvOK boundDeg st' ρ dom' ∧
    (∀ u ∈ dom', u ∈ dom ∨ u ∈ ψ.atoms) ∧
    (∀ u ∉ dom', ρ u = if u ∈ φ.vars then X u else 0) ∧
    PureB st' boundDeg (aeval ρ (ψ.truthPoly R)) 0 ψ.size ∧
    Nonempty (LinB F st' boundDeg
      (aeval ρ (ψ.truthPoly R) * (1 - aeval ρ (ψ.truthPoly R))) 0 (2 * ψ.size))

private theorem compileProp_atom [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (henv : EnvOK boundDeg st ρ dom)
    (hunbound : ∀ u ∉ dom, ρ u = if u ∈ φ.vars then X u else 0) (v : V) :
    PropCompiled φ F boundDeg st ρ dom (.atom v) := by
  have pack {st' dom'} (e : st.Extends st') (hn : st'.nodes ≤ st.nodes + 17)
      (he : EnvOK boundDeg st' ρ dom') (hd : ∀ u ∈ dom', u ∈ dom ∨ u = v)
      (hu : ∀ u ∉ dom', ρ u = if u ∈ φ.vars then X u else 0) (hv : v ∈ dom') :
      PropCompiled φ F boundDeg st ρ dom (.atom v) :=
    let ⟨hp, ⟨hl⟩⟩ := he v hv
    ⟨st', dom', e, hn, he,
      fun u hu' => (hd u hu').imp_right fun h => by simp [Proposition.atoms, h],
      hu, by simpa [Proposition.size] using hp,
      ⟨⟨hl.poly, hl.build, hl.lin, by simpa using hl.subst,
        fun hb => (hl.deg hb).trans (by simp [Proposition.size])⟩⟩⟩
  by_cases hmem : v ∈ dom
  · exact pack (.refl st) (by omega) henv (fun _ => Or.inl) hunbound hmem
  · suffices ∃ st' : DAGState V R F.length, st.Extends st' ∧ st'.nodes ≤ st.nodes + 17 ∧
        PureB st' boundDeg (ρ v) 0 1 ∧ Nonempty (LinB F st' boundDeg (ρ v * (1 - ρ v)) 0 1) from
      this.elim fun st' ⟨e, hn, hpv, ⟨hlv⟩⟩ => pack (dom' := insert v dom) e hn
        (fun u hu => hu.elim (fun h => h ▸ ⟨hpv, ⟨hlv⟩⟩) (envOK_mono e henv u))
        (fun _ => Or.symm)
        (fun u hu => hunbound u fun h => hu (Set.mem_insert_of_mem _ h)) (Set.mem_insert v dom)
    by_cases hv : v ∈ φ.vars
    · have hρv : ρ v = X v := by simpa [hv] using hunbound v hmem
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hboolF v hv)
      obtain ⟨st₁, e₁, hn₁, hw₁⟩ := (Build.input (Sum.inl v)).run (st := st)
      obtain ⟨st₂, e₂, hn₂, hw₂⟩ := (Build.input (Sum.inr idx)).neg.run (st := st₁)
      exact ⟨st₂, e₁.trans e₂, by omega,
        ⟨.mem (by simpa [hρv, rename_X] using e₂ _ hw₁), fun _ => by total_degree [hρv]⟩,
        ⟨⟨-X (Sum.inr idx), .mem hw₂, isLinearInAxioms_neg (IPS.isLinearInAxioms_X_inr idx), by
          rw [hρv, substAxioms_neg, IPS.substAxioms_X_inr, hidx, boolAxiom]
          ring, fun _ => by total_degree⟩⟩⟩
    · have hρv : ρ v = 0 := by simpa [hv] using hunbound v hmem
      obtain ⟨st₁, e₁, hn₁, hw₁⟩ := (Build.const (0 : R)).run (st := st)
      rw [map_zero] at hw₁
      exact ⟨st₁, e₁, by omega, ⟨.mem (by simpa [hρv] using hw₁), fun _ => by simp [hρv]⟩,
        ⟨⟨0, .mem hw₁, by simp, by simp [hρv, IPS.substAxioms], fun _ => by simp⟩⟩⟩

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
  obtain ⟨st₁, dom₁, e₁, hn₁, he₁, hd₁, hub₁, pA, ⟨lA⟩⟩ := hA
  obtain ⟨st₂, dom₂, e₂, hn₂, he₂, hd₂, hub₂, pB, ⟨lB⟩⟩ := hB st₁ dom₁ he₁ hub₁
  obtain ⟨st₃, e₃, hn₃, pA'⟩ := maybeOneSub flipA (pA.mono e₂)
  obtain ⟨st₄, e₄, hn₄, pB'⟩ := maybeOneSub flipB (pB.mono e₃)
  obtain ⟨st₅, e₅, hn₅, pOut⟩ := maybeOneSub flipOut ((pA'.mono e₄).mul pB')
  let e₂₅ := (e₃.trans e₄).trans e₅
  let L := (((pB'.mono e₅).mul (pB'.mono e₅)).mulLin (lA.mono (e₂.trans e₂₅))).add
    ((pA'.mono (e₄.trans e₅)).mulLin (lB.mono e₂₅))
  obtain ⟨st₆, e₆, hn₆, hBψ⟩ := L.build.run
  have hval_eq : aeval ρ (ψ.truthPoly R) =
      let a := if flipA then 1 - aeval ρ (A.truthPoly R) else aeval ρ (A.truthPoly R)
      let b := if flipB then 1 - aeval ρ (B.truthPoly R) else aeval ρ (B.truthPoly R)
      if flipOut then 1 - a * b else a * b := by
    cases flipA <;> cases flipB <;> cases flipOut <;> simp [htruth]
  refine ⟨st₆, dom₂, (e₁.trans e₂).trans (e₂₅.trans e₆), by omega, envOK_mono (e₂₅.trans e₆) he₂,
    dom_step hd₁ hd₂ (fun _ h => hatoms ▸ List.mem_append_left _ h)
      (fun _ h => hatoms ▸ List.mem_append_right _ h), hub₂,
    hval_eq ▸ ⟨(pOut.mono e₆).build, fun hb => (pOut.deg hb).trans (by omega)⟩,
    ⟨⟨L.poly, .mem hBψ, L.lin, L.subst.trans ?_, fun hb => (L.deg hb).trans (by omega)⟩⟩⟩
  rw [hval_eq]
  cases flipA <;> cases flipB <;> cases flipOut <;>
    simp only [↓reduceIte, Bool.false_eq_true] <;> ring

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
    rw [map_zero] at hw₁
    exact ⟨st₁, dom, e₁, hn₁.trans (by simp [Proposition.size]), envOK_mono e₁ henv,
      fun _ => Or.inl, hunbound, ⟨.mem (by simpa using hw₁), fun _ => by simp⟩,
      ⟨⟨0, .mem hw₁, by simp, by simp [IPS.substAxioms], fun _ => by simp⟩⟩⟩
  | and _ _ hA hB => exact compileProp_bin false false false rfl rfl rfl (hA _ _ henv hunbound) hB
  | or _ _ hA hB => exact compileProp_bin true true true rfl rfl rfl (hA _ _ henv hunbound) hB
  | imp _ _ hA hB => exact compileProp_bin false true true rfl rfl rfl (hA _ _ henv hunbound) hB

/-! ### 2. Compilation of all 9 `Frege.IsAxiom` schemas -/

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

private theorem axiomCompiled_of_linB [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    {boundDeg : Bool} {st st₁ : DAGState V R F.length} {ρ : V → MvPolynomial V R}
    {dom dom₁ : Set V} {ψ : Frege.Formula V} {v : MvPolynomial V R} {k d : ℕ}
    (e : st.Extends st₁) (hn : st₁.nodes + k ≤ st.nodes + 17 * ψ.size)
    (he : EnvOK boundDeg st₁ ρ dom₁) (hdom : ∀ u ∈ dom₁, u ∈ dom ∨ u ∈ ψ.atoms)
    (hub : ∀ u ∉ dom₁, ρ u = if u ∈ φ.vars then X u else 0)
    (L : LinB F st₁ boundDeg v k d) (hval : v = aeval ρ (ψ.falsityPoly R))
    (hdeg : d ≤ ψ.size) : AxiomCompiled φ F boundDeg st ρ dom ψ :=
  let ⟨st₂, e₂, hn₂, hQ⟩ := L.build.run
  ⟨st₂, dom₁, L.poly, e.trans e₂, by omega, envOK_mono e₂ he, hdom, hub, hQ, L.lin,
    L.subst.trans hval, fun h => (L.deg h).trans hdeg⟩

private theorem compileAxiom_bin [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (henv : EnvOK boundDeg st ρ dom)
    (hunbound : ∀ u ∉ dom, ρ u = if u ∈ φ.vars then X u else 0)
    (A B ψ : Frege.Formula V) {v : MvPolynomial V R} {k d : ℕ}
    (mk : ∀ {st'}, PureB st' boundDeg (aeval ρ (A.truthPoly R)) 0 A.size →
      PureB st' boundDeg (aeval ρ (B.truthPoly R)) 0 B.size →
      LinB F st' boundDeg (aeval ρ (A.truthPoly R) * (1 - aeval ρ (A.truthPoly R))) 0
        (2 * A.size) →
      LinB F st' boundDeg (aeval ρ (B.truthPoly R) * (1 - aeval ρ (B.truthPoly R))) 0
        (2 * B.size) →
      LinB F st' boundDeg v k d)
    (hvarsA : ∀ u ∈ A.atoms, u ∈ ψ.atoms) (hvarsB : ∀ u ∈ B.atoms, u ∈ ψ.atoms)
    (hk : 17 * A.size + 17 * B.size + k ≤ 17 * ψ.size)
    (hval : v = aeval ρ (ψ.falsityPoly R)) (hdeg : d ≤ ψ.size) :
    AxiomCompiled φ F boundDeg st ρ dom ψ :=
  (compileProp hboolF boundDeg st ρ dom henv hunbound A).elim
    fun _ ⟨_, e₁, hn₁, he₁, hd₁, hu₁, pA, ⟨lA⟩⟩ =>
      (compileProp hboolF boundDeg _ ρ _ he₁ hu₁ B).elim
        fun _ ⟨_, e₂, hn₂, he₂, hd₂, hu₂, pB, ⟨lB⟩⟩ =>
          axiomCompiled_of_linB (e₁.trans e₂) (by omega) he₂
            (dom_step hd₁ hd₂ hvarsA hvarsB) hu₂ (mk (pA.mono e₂) pB (lA.mono e₂) lB) hval hdeg

private theorem compileAxiom_tern [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (henv : EnvOK boundDeg st ρ dom)
    (hunbound : ∀ u ∉ dom, ρ u = if u ∈ φ.vars then X u else 0)
    (A B C ψ : Frege.Formula V) {v : MvPolynomial V R} {k d : ℕ}
    (mk : ∀ {st'}, PureB st' boundDeg (aeval ρ (A.truthPoly R)) 0 A.size →
      PureB st' boundDeg (aeval ρ (B.truthPoly R)) 0 B.size →
      PureB st' boundDeg (aeval ρ (C.truthPoly R)) 0 C.size →
      LinB F st' boundDeg (aeval ρ (A.truthPoly R) * (1 - aeval ρ (A.truthPoly R))) 0
        (2 * A.size) →
      LinB F st' boundDeg (aeval ρ (B.truthPoly R) * (1 - aeval ρ (B.truthPoly R))) 0
        (2 * B.size) →
      LinB F st' boundDeg (aeval ρ (C.truthPoly R) * (1 - aeval ρ (C.truthPoly R))) 0
        (2 * C.size) →
      LinB F st' boundDeg v k d)
    (hA : ∀ u ∈ A.atoms, u ∈ ψ.atoms) (hB : ∀ u ∈ B.atoms, u ∈ ψ.atoms)
    (hC : ∀ u ∈ C.atoms, u ∈ ψ.atoms)
    (hk : 17 * A.size + 17 * B.size + 17 * C.size + k ≤ 17 * ψ.size)
    (hval : v = aeval ρ (ψ.falsityPoly R)) (hdeg : d ≤ ψ.size) :
    AxiomCompiled φ F boundDeg st ρ dom ψ :=
  (compileProp hboolF boundDeg st ρ dom henv hunbound A).elim
    fun _ ⟨_, e₁, hn₁, he₁, hd₁, hu₁, pA, ⟨lA⟩⟩ =>
      (compileProp hboolF boundDeg _ ρ _ he₁ hu₁ B).elim
        fun _ ⟨_, e₂, hn₂, he₂, hd₂, hu₂, pB, ⟨lB⟩⟩ =>
          (compileProp hboolF boundDeg _ ρ _ he₂ hu₂ C).elim
            fun _ ⟨_, e₃, hn₃, he₃, hd₃, hu₃, pC, ⟨lC⟩⟩ =>
              axiomCompiled_of_linB ((e₁.trans e₂).trans e₃) (by omega) he₃
                (dom_step (dom_step hd₁ hd₂ hA hB) hd₃ (fun _ => id) hC) hu₃
                (mk (pA.mono (e₂.trans e₃)) (pB.mono e₃) pC
                  (lA.mono (e₂.trans e₃)) (lB.mono e₃) lC) hval hdeg

private theorem compileAxiom [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (boundDeg : Bool) (st : DAGState V R F.length) (ρ : V → MvPolynomial V R)
    (dom : Set V) (henv : EnvOK boundDeg st ρ dom)
    (hunbound : ∀ u ∉ dom, ρ u = if u ∈ φ.vars then X u else 0)
    {ψ : Frege.Formula V} (hax : Frege.IsAxiom ψ) :
    AxiomCompiled φ F boundDeg st ρ dom ψ := by
  let bin := compileAxiom_bin hboolF boundDeg st ρ dom henv hunbound
  let tern := compileAxiom_tern hboolF boundDeg st ρ dom henv hunbound
  refine match hax with
    | .s A B C => tern A B C _ (fun pA pB pC lA lB lC =>
        (((((pA.mul pB).mul pC.oneSub).oneSub.mul pC.oneSub |>.mul pB.oneSub).mulLin lA).add
          ((pC.oneSub.mul pC.oneSub).mulLin (((pB.mul pB).mulLin lA).add (pA.mulLin lB)))).add
          ((pA.mul pB).mulLin lC)) ?_ ?_ ?_ ?_ ?_ ?_
    | .orElim A B C => tern A B C _ (fun pA pB pC lA lB lC =>
        ((pB.mul pC.oneSub).oneSub.mulLin
            (((pC.oneSub.mul pC.oneSub).mulLin lA).add (pA.mulLin lC))).add
          (((pA.mul pC.oneSub).oneSub.mul pA.oneSub).mulLin
            (((pC.oneSub.mul pC.oneSub).mulLin lB).add (pB.mulLin lC)))) ?_ ?_ ?_ ?_ ?_ ?_
    | .dne A => bin A A _ (fun _ _ lA _ => lA) ?_ ?_ ?_ ?_ ?_
    | .andIntro A B =>
        bin A B _ (fun pA pB lA lB => ((pB.mul pB).mulLin lA).add (pA.mulLin lB)) ?_ ?_ ?_ ?_ ?_
    | .k A B => bin A B _ (fun _ pB lA _ => pB.mulLin lA) ?_ ?_ ?_ ?_ ?_
    | .andElimL A B => bin A B _ (fun _ pB lA _ => pB.mulLin lA) ?_ ?_ ?_ ?_ ?_
    | .andElimR A B => bin B A _ (fun _ pB lA _ => pB.mulLin lA) ?_ ?_ ?_ ?_ ?_
    | .orIntroL A B => bin A B _ (fun _ pB lA _ => pB.oneSub.mulLin lA) ?_ ?_ ?_ ?_ ?_
    | .orIntroR A B => bin B A _ (fun _ pB lA _ => pB.oneSub.mulLin lA) ?_ ?_ ?_ ?_ ?_
  all_goals first
    | exact fun _ h => by simp [Proposition.atoms, h]
    | (simp only [Proposition.size]
       omega)
    | (simp only [Proposition.falsityPoly, Proposition.truthPoly, map_sub, map_one, map_mul]
       ring1)
    | (simp only [Proposition.falsityPoly, Proposition.truthPoly, map_sub, map_one, map_mul,
         map_zero]
       ring)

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

private theorem proofCompiled_cons [DecidableEq V] {boundDeg : Bool} {φ : CNF V}
    {F : List (MvPolynomial V R)} {st₀ st st' : DAGState V R F.length} {baseDeg : ℕ}
    {L : List (Frege.Formula V)} {ψ : Frege.Formula V}
    {ρ ρ' : V → MvPolynomial V R} {dom dom' : Set V} {Qnew : MvPolynomial (V ⊕ Fin F.length) R}
    (e₀ : st₀.Extends st) (ext : st.Extends st')
    (hn : st.nodes ≤ st₀.nodes + 23 * Frege.proofSize L)
    (hn' : st'.nodes ≤ st.nodes + 23 * ψ.size)
    (henv' : EnvOK boundDeg st' ρ' dom')
    (hρφ' : ∀ u ∈ φ.vars, ρ' u = X u)
    (hdom : ∀ u ∈ dom, u ∈ φ.vars ∨ ∃ χ ∈ L, u ∈ χ.atoms)
    (hdom' : ∀ u ∈ dom', u ∈ dom ∨ u ∈ ψ.atoms)
    (hub' : ∀ u ∉ dom', ρ' u = if u ∈ φ.vars then X u else 0)
    (hinv : ∀ ξ ∈ L, ∃ Q : MvPolynomial (V ⊕ Fin F.length) R,
      st.Has Q ∧ IPS.IsLinearInAxioms Q ∧
      IPS.substAxioms F Q = aeval ρ (ξ.falsityPoly R) ∧
      (boundDeg = true → Q.totalDegree ≤ Frege.proofSize L + baseDeg))
    (hagree : ∀ ξ ∈ L, aeval ρ' (ξ.falsityPoly R) = aeval ρ (ξ.falsityPoly R))
    (hQnew : st'.Has Qnew) (hlin_new : IPS.IsLinearInAxioms Qnew)
    (hsub_new : IPS.substAxioms F Qnew = aeval ρ' (ψ.falsityPoly R))
    (hdeg_new : boundDeg = true → Qnew.totalDegree ≤ Frege.proofSize (ψ :: L) + baseDeg) :
    ProofCompiled boundDeg φ F st₀ baseDeg (ψ :: L) :=
  ⟨st', ρ', dom', e₀.trans ext,
    (Frege.proofSize_cons ψ L).symm ▸
      (by omega : st'.nodes ≤ st₀.nodes + 23 * (ψ.size + Frege.proofSize L)),
    henv', hρφ', fun u hu => (hdom' u hu).elim
      (fun h => (hdom u h).imp_right fun ⟨χ, hχ, huχ⟩ => ⟨χ, List.mem_cons_of_mem _ hχ, huχ⟩)
      (fun h => Or.inr ⟨ψ, List.mem_cons_self, h⟩), hub', fun ξ hξ =>
    (List.mem_cons.1 hξ).elim (fun h => h.symm ▸ ⟨Qnew, hQnew, hlin_new, hsub_new, hdeg_new⟩)
      fun hξ' => (hinv ξ hξ').elim fun Q ⟨hQ, hlin, hsub, hdeg⟩ =>
        ⟨Q, ext _ hQ, hlin, hsub.trans (hagree ξ hξ').symm,
          fun hb => (hdeg hb).trans (by simp [Frege.proofSize_cons])⟩⟩

private theorem compileStep_hyp [DecidableEq V] {boundDeg : Bool} {φ : CNF V}
    {F : List (MvPolynomial V R)} {st₀ : DAGState V R F.length} {baseDeg : ℕ}
    (hclause : ClauseHandler φ F st₀ baseDeg) {L : List (Frege.Formula V)} {ψ : Frege.Formula V}
    (hψ : ψ ∈ φ.map Clause.toFormula) (ih : ProofCompiled boundDeg φ F st₀ baseDeg L) :
    ProofCompiled boundDeg φ F st₀ baseDeg (ψ :: L) := by
  obtain ⟨st, ρ, dom, e₀, hn, henv, hρφ, hdom, hub, hinv⟩ := ih
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hψ
  obtain ⟨st', Qc, ext, hnc, hQc, hlin_c, hsub_c, hdeg_c⟩ := hclause st e₀ c hc
  have := Frege.Formula.one_le_size c.toFormula
  exact proofCompiled_cons e₀ ext hn (by omega) (envOK_mono ext henv) hρφ hdom (fun _ => Or.inl)
    hub hinv (fun _ _ => rfl) hQc hlin_c (hsub_c.trans (by
      rw [Proposition.aeval_falsityPoly_congr fun u hu =>
        let ⟨b, hb⟩ := Clause.mem_atoms_toFormula.1 hu
        hρφ u (CNF.mem_vars.2 ⟨c, hc, b, hb⟩), aeval_X_left_apply]))
    fun _ => hdeg_c.trans (by omega)

private theorem compileStep_ax [DecidableEq V] {boundDeg : Bool} {φ : CNF V}
    {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    {st₀ : DAGState V R F.length} {baseDeg : ℕ} {L : List (Frege.Formula V)} {ψ : Frege.Formula V}
    (hax : Frege.IsAxiom ψ) (ih : ProofCompiled boundDeg φ F st₀ baseDeg L) :
    ProofCompiled boundDeg φ F st₀ baseDeg (ψ :: L) :=
  ih.elim fun _ ⟨_, _, e₀, hn, henv, hρφ, hdom, hub, hinv⟩ =>
    (compileAxiom hboolF boundDeg _ _ _ henv hub hax).elim fun _ ⟨_, _, ext, hna, henv', hdom',
        hub', hQw, hlin_w, hsub_w, hdeg_w⟩ =>
      proofCompiled_cons e₀ ext hn (by omega) henv' hρφ hdom hdom' hub' hinv (fun _ _ => rfl) hQw
        hlin_w hsub_w fun hb => (hdeg_w hb).trans
          ((Frege.proofSize_cons ψ L).symm ▸ Nat.le_add_right_of_le (Nat.le_add_right _ _))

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
  obtain ⟨st₁, dom₁, e₁, hn₁, henv₁, hdom₁, hub₁, pχ, _⟩ :=
    compileProp hboolF boundDeg st ρ dom henv hub χ
  let L := (pχ.oneSub.mulLin ⟨Q₁, .mem (e₁ _ hQ₁), hl₁, hs₁, hd₁⟩).add
    ⟨Q₂, .mem (e₁ _ hQ₂), hl₂, hs₂, hd₂⟩
  obtain ⟨st₂, e₂, hn₂, hQnew⟩ := L.build.run
  exact proofCompiled_cons e₀ (e₁.trans e₂) hn (by linarith [Frege.Formula.one_le_size χ])
    (envOK_mono e₂ henv₁) hρφ hdom hdom₁ hub₁ hinv (fun _ _ => rfl) hQnew L.lin (L.subst.trans (by
      simp only [Proposition.falsityPoly, Proposition.truthPoly, map_sub, map_one, map_mul]
      ring))
    fun hb => (L.deg hb).trans (by simp [Frege.proofSize_cons, Nat.add_assoc])

private theorem compileStep_ext [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    {st₀ : DAGState V R F.length} {baseDeg : ℕ} {L : List (Frege.Formula V)}
    {v : V} {ψ : Frege.Formula V}
    (hvψ : v ∉ ψ.atoms) (hvΓ : ∀ γ ∈ φ.map Clause.toFormula, v ∉ γ.atoms)
    (hvL : ∀ χ ∈ L, v ∉ χ.atoms) (ih : ProofCompiled false φ F st₀ baseDeg L) :
    ProofCompiled false φ F st₀ baseDeg (Frege.Formula.iff (Frege.Formula.var v) ψ :: L) := by
  obtain ⟨st, ρ, dom, e₀, hn, henv, hρφ, hdom, hub, hinv⟩ := ih
  obtain ⟨st₁, dom₁, e₁, hn₁, henv₁, hdom₁, hub₁, pψ, ⟨lψ⟩⟩ :=
    compileProp hboolF false st ρ dom henv hub ψ
  let tψ := aeval ρ (ψ.truthPoly R)
  let L := PureB.mulLin (⟨(by simp [map_ofNat] : C (2 : R) - rename Sum.inl (tψ * (1 - tψ)) =
      rename Sum.inl (2 - tψ * (1 - tψ))) ▸ (Build.const (2 : R)).sub (pψ.mul pψ.oneSub).build,
    by simp⟩ : PureB st₁ false (2 - tψ * (1 - tψ)) _ 0) lψ
  obtain ⟨st₂, e₂, hn₂, hQnew⟩ := L.build.run
  let ρ' := Function.update ρ v tψ
  have hvφ : v ∉ φ.vars := fun h =>
    (CNF.exists_mem_atoms_map_toFormula.2 h).elim fun γ ⟨hγ, hvγ⟩ => hvΓ γ hγ hvγ
  have hv_dom₁ : v ∉ dom₁ := fun hv =>
    (hdom₁ v hv).elim (fun h0 => (hdom v h0).elim hvφ fun ⟨χ, hχ, hvχ⟩ => hvL χ hχ hvχ) hvψ
  exact proofCompiled_cons (ρ' := ρ') (dom' := insert v dom₁) e₀ (e₁.trans e₂) hn
    (by simp only [Frege.Formula.size_iff, Proposition.size]
        omega)
    (fun u hu => hu.elim
      (fun h => h ▸ ⟨⟨by simpa [ρ'] using (pψ.mono e₂).build, by simp⟩,
        ⟨⟨lψ.poly, (lψ.mono e₂).build, lψ.lin, by simpa [ρ'] using lψ.subst, by simp⟩⟩⟩)
      fun hu₁ => by
        simpa [ρ', show u ≠ v from fun h => hv_dom₁ (h ▸ hu₁)] using envOK_mono e₂ henv₁ u hu₁)
    (fun u hu => by update_simp [ρ', fun h : u = v => hvφ (h ▸ hu)] using hρφ u hu) hdom
    (fun u hu => hu.elim
      (fun h => Or.inr (by simp [h, Frege.Formula.iff, Frege.Formula.var, Proposition.atoms]))
      fun hu₁ => (hdom₁ u hu₁).imp_right fun h => by simp [Frege.Formula.iff, Proposition.atoms, h])
    (fun u hu => by
      have huv : u ≠ v := fun h => hu (h ▸ Set.mem_insert _ _)
      update_simp [ρ'] using hub₁ u fun h => hu (Set.mem_insert_of_mem _ h))
    hinv (fun ξ hξ => Proposition.aeval_falsityPoly_congr fun u hu => by
      update_simp [ρ', fun h : u = v => hvL ξ hξ (h ▸ hu)])
    hQnew L.lin (L.subst.trans (by
      have htψ_congr : aeval ρ' (ψ.truthPoly R) = tψ := Proposition.aeval_truthPoly_congr
        fun u hu => by update_simp [ρ', fun h : u = v => hvψ (h ▸ hu)]
      simp only [Proposition.falsityPoly, Frege.Formula.iff, Frege.Formula.var,
        Proposition.truthPoly, map_sub, map_one, map_mul, aeval_X, htψ_congr, ρ',
        Function.update_self]
      ring)) (by simp)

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
