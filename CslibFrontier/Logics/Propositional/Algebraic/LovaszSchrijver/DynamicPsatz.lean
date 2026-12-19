/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Basic
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Parity
import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Internal
import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Resolution
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.TseitinExpander
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dynamic Positivstellensatz Calculus and Comparison with Static `SOS.Psatz`

Degree-bounded dynamic Positivstellensatz (`DynamicPsatz`) [GrigorievHirschPasechnik2002]:
`LS ≤_p DynamicPsatz (deg 2)`, degree-`2` CNF completeness, exact equivalence between formal-degree
dynamic and static `SOS.Psatz` (`formalRefutable_iff_static`), eventual equivalence, fixed-degree
separation `StaticPsatz (deg 2) ⊊ DynamicPsatz (deg 2)`, and the `Ω(n)` expander Tseitin
formal-degree lower bound.
-/

public section

open MvPolynomial Finset

namespace Cslib.Logic.PL.DynamicPsatz

variable {σ R : Type*} [CommRing R] [LinearOrder R]

/-- Constructors for `DynamicPsatz.rules`. -/
inductive Rule (I E : Set (MvPolynomial σ R)) (d : ℕ) :
    LineRule (MvPolynomial σ R) → Prop where
  | eqMul {g : MvPolynomial σ R} (hg : g ∈ E) (h : MvPolynomial σ R)
      (hd : (h * g).totalDegree ≤ d) : Rule I E d ⟨[], h * g⟩
  | const {c : R} (hc : 0 ≤ c) : Rule I E d ⟨[], C c⟩
  | sq (s : MvPolynomial σ R) (hd : 2 * s.totalDegree ≤ d) : Rule I E d ⟨[], s ^ 2⟩
  | add (p q : MvPolynomial σ R) : Rule I E d ⟨[p, q], p + q⟩
  | smul {c : R} (hc : 0 ≤ c) (p : MvPolynomial σ R) : Rule I E d ⟨[p], C c * p⟩
  | mul {p q : MvPolynomial σ R} (hd : p.totalDegree + q.totalDegree ≤ d) :
      Rule I E d ⟨[p, q], p * q⟩

/-- Inference rules of the **degree-`d` dynamic Positivstellensatz calculus**
[GrigorievHirschPasechnik2002]: equation multiples `h * g`, nonnegative constants `C c`, squares
`s ^ 2` (`2 deg s ≤ d`), addition, nonnegative scaling, and dynamic multiplication `p * q`
whenever `p.totalDegree + q.totalDegree ≤ d`. -/
@[expose] def rules (I E : Set (MvPolynomial σ R)) (d : ℕ) :
    Set (LineRule (MvPolynomial σ R)) :=
  {r | Rule I E d r}

/-- A **degree-`d` dynamic Positivstellensatz proof** from inequalities `I` and equations `E`:
a line-based DAG derivation (`LineProof`) from `{f ∈ I | f.totalDegree ≤ d}` under
`DynamicPsatz.rules I E d`. -/
@[expose] def IsProof (I E : Set (MvPolynomial σ R)) (d : ℕ)
    (ls : List (MvPolynomial σ R)) : Prop :=
  LineProof (rules I E d) {f ∈ I | f.totalDegree ≤ d} ls

/-- Refutability of `(I, E)` in dynamic Positivstellensatz of degree `d`. -/
@[expose] def RefutableInDegree (I E : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∃ ls, IsProof I E d ls ∧ (-1 : MvPolynomial σ R) ∈ ls

/-- Refutability of `(I, E)` in dynamic Positivstellensatz of degree `d` in at most `s` lines. -/
@[expose] def RefutableInDegreeAndSize (I E : Set (MvPolynomial σ R)) (d s : ℕ) : Prop :=
  ∃ ls, IsProof I E d ls ∧ (-1 : MvPolynomial σ R) ∈ ls ∧ ls.length ≤ s

private theorem IsProof.mono {I₁ I₂ E : Set (MvPolynomial σ R)} {d₁ d₂ : ℕ}
    (hI : I₁ ⊆ I₂) (hd : d₁ ≤ d₂) {ls : List (MvPolynomial σ R)} (h : IsProof I₁ E d₁ ls) :
    IsProof I₂ E d₂ ls := by
  refine (LineProof.mono_rules h ?_).mono_hyp fun f hf => ⟨hI hf.1, hf.2.trans hd⟩
  intro _ hr
  cases hr with
  | eqMul hg q hdeg => exact .eqMul hg q (hdeg.trans hd)
  | const hc => exact .const hc
  | sq s hdeg => exact .sq s (hdeg.trans hd)
  | add a b => exact .add a b
  | smul hc a => exact .smul hc a
  | mul hdeg => exact .mul (hdeg.trans hd)

/-- Every line of a degree-`d` dynamic Positivstellensatz proof has total degree at most `d`. -/
theorem IsProof.totalDegree_le {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R)} (h : IsProof I E d ls) :
    ∀ p ∈ ls, p.totalDegree ≤ d := by
  refine LineProof.holds h (fun _ hf => hf.2) fun _ hr hp => ?_
  cases hr with
  | eqMul _ _ hd => exact hd
  | const _ | sq _ _ | mul _ =>
    dsimp only
    total_degree
  | add a b =>
    have := hp a (by simp)
    have := hp b (by simp)
    dsimp only
    total_degree
  | smul _ a =>
    have := hp a (by simp)
    dsimp only
    total_degree

/-- **Soundness of dynamic Positivstellensatz:** every line evaluates to `≥ 0` at every common
solution of `(I, E)` over a strictly ordered commutative ring. -/
theorem IsProof.eval_nonneg [IsStrictOrderedRing R] {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R)} (h : IsProof I E d ls)
    {x : σ → R} (hI : ∀ f ∈ I, 0 ≤ eval x f) (hE : ∀ g ∈ E, eval x g = 0) :
    ∀ p ∈ ls, 0 ≤ eval x p := by
  refine LineProof.holds h (fun f hf => hI f hf.1) fun _ hr hp => ?_
  cases hr with
  | eqMul hg _ _ => simp [hE _ hg]
  | const hc => simpa using hc
  | sq s _ => simpa using sq_nonneg (eval x s)
  | add a b => simpa using add_nonneg (hp a (by simp)) (hp b (by simp))
  | smul hc a => simpa using mul_nonneg hc (hp a (by simp))
  | @mul a b _ => simpa using mul_nonneg (hp a (by simp)) (hp b (by simp))

/-- Soundness of dynamic Positivstellensatz refutations. -/
theorem RefutableInDegree.not_exists_eval [IsStrictOrderedRing R]
    {I E : Set (MvPolynomial σ R)} {d : ℕ} (h : RefutableInDegree I E d) :
    ¬ ∃ x : σ → R, (∀ f ∈ I, 0 ≤ eval x f) ∧ ∀ g ∈ E, eval x g = 0 := by
  rintro ⟨x, hI, hE⟩
  obtain ⟨ls, hp, hneg⟩ := h
  linarith [zero_lt_one (α := R), show (0 : R) ≤ -1 by simpa using hp.eval_nonneg hI hE _ hneg]

/-- Monotonicity of `DynamicPsatz.IsProof` in the degree bound `d₁ ≤ d₂`. -/
theorem IsProof.mono_degree {I E : Set (MvPolynomial σ R)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {ls : List (MvPolynomial σ R)} (h : IsProof I E d₁ ls) : IsProof I E d₂ ls :=
  h.mono Set.Subset.rfl hd

private theorem lsRule_mul_toDynamicPsatz {I' E' : Set (MvPolynomial σ R)}
    {f p : MvPolynomial σ R} (hfI : f ∈ I') (hf : f.totalDegree ≤ 1) (hp : p.totalDegree ≤ 1) :
    let Γ₀ := {q | q ∈ I' ∧ q.totalDegree ≤ 2} ∪
      {y | y ∈ ({ premises := [p], concl := f * p } :
        LineRule (MvPolynomial σ R)).premises.map id}
    ∃ m, LineProof (rules I' E' 2) Γ₀ m ∧ f * p ∈ m ∧ m.length ≤ 3 := by
  intro Γ₀
  refine ⟨[f * p, p, f],
    LineProof.step (R := rules I' E' 2)
      ((LineProof.nil.hyp (Or.inl ⟨hfI, hf.trans (by omega)⟩)).hyp
        (Or.inr (List.mem_map_of_mem (f := id) List.mem_cons_self)))
      (Rule.mul (by omega)) (by simp),
    List.mem_cons_self, by simp⟩

private theorem lsRule_toDynamicPsatz {k : LS.Variant} {Γ : Set (MvPolynomial σ R)}
    {r : LineRule (MvPolynomial σ R)} (hr : LS.Rule k σ R r) :
    let I' := Γ ∪ {p | ∃ v : σ, p = X v ∨ p = 1 - X v}
    let E' := SOS.Psatz.booleanAxioms σ R
    let Γ₀ := {f | f ∈ I' ∧ f.totalDegree ≤ 2} ∪ {y | y ∈ r.premises.map id}
    ∃ m, LineProof (rules I' E' 2) Γ₀ m ∧ r.concl ∈ m ∧ m.length ≤ 3 := by
  intro I' E' Γ₀
  have hprem {x : MvPolynomial σ R} (hx : x ∈ r.premises) : x ∈ Γ₀ :=
    Or.inr (List.mem_map_of_mem (f := id) hx)
  cases hr with
  | nonneg v =>
    exact ⟨[X v], LineProof.nil.hyp (Or.inl ⟨Or.inr ⟨v, Or.inl rfl⟩, by total_degree⟩),
      List.mem_cons_self, by simp⟩
  | leOne v =>
    exact ⟨[1 - X v], LineProof.nil.hyp (Or.inl ⟨Or.inr ⟨v, Or.inr rfl⟩, by total_degree⟩),
      List.mem_cons_self, by simp⟩
  | const hc =>
    exact ⟨[C _], LineProof.step (R := rules I' E' 2) .nil (.const hc) (by simp),
      List.mem_cons_self, by simp⟩
  | boolPos _ v =>
    refine ⟨[X v ^ 2 - X v], ?_, List.mem_cons_self, by simp⟩
    simpa using LineProof.step (R := rules I' E' 2) .nil
      (.eqMul (SOS.Psatz.X_sq_sub_X_mem_booleanAxioms v) 1 (by total_degree)) (by simp)
  | boolNeg _ v =>
    refine ⟨[X v - X v ^ 2], ?_, List.mem_cons_self, by simp⟩
    rw [show (X v - X v ^ 2 : MvPolynomial σ R) = (-1) * (X v ^ 2 - X v) by ring]
    exact LineProof.step (R := rules I' E' 2) .nil
      (.eqMul (SOS.Psatz.X_sq_sub_X_mem_booleanAxioms v) (-1) (by total_degree)) (by simp)
  | @sq _ c s hc hs =>
    exact ⟨[C c * s ^ 2, s ^ 2],
      LineProof.step (R := rules I' E' 2)
        (LineProof.step (R := rules I' E' 2) .nil (.sq s (by omega)) (by simp))
        (.smul hc _) (by simp),
      List.mem_cons_self, by simp⟩
  | add p q =>
    exact ⟨[p + q, q, p],
      LineProof.step (R := rules I' E' 2)
        ((LineProof.nil.hyp (hprem List.mem_cons_self)).hyp
          (hprem (List.mem_cons_of_mem _ List.mem_cons_self)))
        (.add p q) (by simp [or_comm]),
      List.mem_cons_self, by simp⟩
  | @smul c hc p =>
    exact ⟨[C c * p, p],
      LineProof.step (R := rules I' E' 2) (LineProof.nil.hyp (hprem List.mem_cons_self))
        (.smul hc p) (by simp),
      List.mem_cons_self, by simp⟩
  | @mulX v p hp =>
    exact lsRule_mul_toDynamicPsatz (Or.inr ⟨v, Or.inl rfl⟩) (totalDegree_X_le v) hp
  | @mulOneSubX v p hp =>
    exact lsRule_mul_toDynamicPsatz (Or.inr ⟨v, Or.inr rfl⟩) (totalDegree_one_sub_X_le v) hp

/-- **Lovász–Schrijver (`boxLift`, `LS`, `LS_+`) simulates into degree-`2` dynamic
Positivstellensatz with at most factor-`3` size overhead** [GrigorievHirschPasechnik2002]: for any
constraints `Γ` of total degree at most `2`, every `LS.IsProof` derivation `ls` lifts to a
`DynamicPsatz` proof of degree `2` from `Γ ∪ {X v, 1 - X v}` and `SOS.Psatz.booleanAxioms` of
length at most `3 * ls.length`. -/
theorem _root_.Cslib.Logic.PL.LS.IsProof.toDynamicPsatz {k : LS.Variant}
    {Γ : Set (MvPolynomial σ R)} (hΓ : ∀ f ∈ Γ, f.totalDegree ≤ 2)
    {ls : List (MvPolynomial σ R)} (h : LS.IsProof k Γ ls) :
    ∃ ls', IsProof (Γ ∪ {p | ∃ v : σ, p = X v ∨ p = 1 - X v})
      (SOS.Psatz.booleanAxioms σ R) 2 ls' ∧ (∀ p ∈ ls, p ∈ ls') ∧
      ls'.length ≤ 3 * ls.length :=
  LineProof.simulate id 3 h
    (fun p hp _ => ⟨[p], LineProof.nil.hyp ⟨Or.inl hp, hΓ p hp⟩, List.mem_cons_self, by simp⟩)
    (fun _ hr _ _ => lsRule_toDynamicPsatz hr)

/-- Refutation simulation `LS / LS_+ ≤_p DynamicPsatz (deg 2)`. -/
theorem _root_.Cslib.Logic.PL.LS.RefutableInSize.toDynamicPsatz {k : LS.Variant}
    {Γ : Set (MvPolynomial σ R)} (hΓ : ∀ f ∈ Γ, f.totalDegree ≤ 2) {s : ℕ}
    (h : LS.RefutableInSize k Γ s) :
    RefutableInDegreeAndSize (Γ ∪ {p | ∃ v : σ, p = X v ∨ p = 1 - X v})
      (SOS.Psatz.booleanAxioms σ R) 2 (3 * s) := by
  obtain ⟨ls, hp, hneg, hlen⟩ := h
  obtain ⟨ls', hp', hmem, hlen'⟩ := hp.toDynamicPsatz hΓ
  exact ⟨ls', hp', hmem _ hneg, hlen'.trans (Nat.mul_le_mul_left 3 hlen)⟩

/-! ### Formal-degree dynamic Positivstellensatz and static equivalence -/

/-- Constructors for `DynamicPsatz.formalRules`. -/
inductive FormalRule (I E : Set (MvPolynomial σ R)) (d : ℕ) :
    LineRule (MvPolynomial σ R × ℕ) → Prop where
  | eqMul {g : MvPolynomial σ R} (hg : g ∈ E) (h : MvPolynomial σ R)
      (hd : (h * g).totalDegree ≤ d) : FormalRule I E d ⟨[], (h * g, (h * g).totalDegree)⟩
  | const {c : R} (hc : 0 ≤ c) : FormalRule I E d ⟨[], (C c, 0)⟩
  | sq (s : MvPolynomial σ R) (hd : 2 * s.totalDegree ≤ d) :
      FormalRule I E d ⟨[], (s ^ 2, 2 * s.totalDegree)⟩
  | add (p q : MvPolynomial σ R) (k₁ k₂ : ℕ) :
      FormalRule I E d ⟨[(p, k₁), (q, k₂)], (p + q, max k₁ k₂)⟩
  | smul {c : R} (hc : 0 ≤ c) (p : MvPolynomial σ R) (k : ℕ) :
      FormalRule I E d ⟨[(p, k)], (C c * p, k)⟩
  | mul (p q : MvPolynomial σ R) (k₁ k₂ : ℕ) (hk : k₁ + k₂ ≤ d) :
      FormalRule I E d ⟨[(p, k₁), (q, k₂)], (p * q, k₁ + k₂)⟩

/-- Formal-degree-tracked dynamic Positivstellensatz rules over pairs `(p, k)` with explicit
degree bound `k ≤ d`. -/
@[expose] def formalRules (I E : Set (MvPolynomial σ R)) (d : ℕ) :
    Set (LineRule (MvPolynomial σ R × ℕ)) :=
  {r | FormalRule I E d r}

/-- Formal-degree-tracked dynamic Positivstellensatz derivation of degree at most `d`. -/
@[expose] def FormalIsProof (I E : Set (MvPolynomial σ R)) (d : ℕ)
    (ls : List (MvPolynomial σ R × ℕ)) : Prop :=
  LineProof (formalRules I E d) {qk | qk.1 ∈ I ∧ qk.2 = qk.1.totalDegree ∧ qk.2 ≤ d} ls

/-- Formal-degree-`d` dynamic Positivstellensatz refutability. -/
@[expose] def FormalRefutable (I E : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∃ ls k, k ≤ d ∧ FormalIsProof I E d ls ∧ ((-1 : MvPolynomial σ R), k) ∈ ls

private theorem FormalIsProof.totalDegree_le_snd {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls) :
    ∀ qk ∈ ls, qk.1.totalDegree ≤ qk.2 := by
  refine LineProof.holds h (fun _ ⟨_, heq, _⟩ => heq.symm.le) fun _ hr hp => ?_
  cases hr with
  | eqMul _ _ _ => exact le_rfl
  | const _ | sq _ _ =>
    dsimp only
    total_degree
  | add a b k₁ k₂ =>
    have := hp (a, k₁) (by simp)
    have := hp (b, k₂) (by simp)
    dsimp only
    total_degree
  | smul _ a k =>
    have := hp (a, k) (by simp)
    dsimp only
    total_degree
  | mul a b k₁ k₂ _ =>
    have := hp (a, k₁) (by simp)
    have := hp (b, k₂) (by simp)
    dsimp only
    total_degree

private theorem FormalIsProof.toIsProof {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls) :
    IsProof I E d (ls.map Prod.fst) := by
  induction h with
  | nil => exact .nil
  | hyp _ hx ih => exact ih.hyp ⟨hx.1, hx.2.1 ▸ hx.2.2⟩
  | @step ls _ hls hr hprem ih =>
    have hmap {a k} (hm : (a, k) ∈ ls) : a ∈ ls.map Prod.fst := List.mem_map_of_mem hm
    cases hr with
    | eqMul hg q hd => exact LineProof.step ih (.eqMul hg q hd) (by simp)
    | const hc => exact LineProof.step ih (.const hc) (by simp)
    | sq s hd => exact LineProof.step ih (.sq s hd) (by simp)
    | add a b k₁ k₂ =>
      exact LineProof.step ih (.add a b) fun x hx => by
        rcases List.mem_cons.1 hx with h | hx
        · exact h ▸ hmap (hprem (a, k₁) (by simp))
        · exact List.mem_singleton.1 hx ▸ hmap (hprem (b, k₂) (by simp))
    | smul hc a k =>
      exact LineProof.step ih (.smul hc a) fun x hx =>
        List.mem_singleton.1 hx ▸ hmap (hprem (a, k) (by simp))
    | mul a b k₁ k₂ hk =>
      have ha := hprem (a, k₁) (by simp)
      have hb := hprem (b, k₂) (by simp)
      have hdeg := (Nat.add_le_add (FormalIsProof.totalDegree_le_snd hls _ ha)
        (FormalIsProof.totalDegree_le_snd hls _ hb)).trans hk
      exact LineProof.step ih (.mul hdeg) fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hmap ha
        · exact List.mem_singleton.1 hx ▸ hmap hb

private theorem cone_add_max {I E : Set (MvPolynomial σ R)}
    {a b : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (ha : a ∈ SOS.Psatz.cone I E d₁) (hb : b ∈ SOS.Psatz.cone I E d₂) :
    a + b ∈ SOS.Psatz.cone I E (max d₁ d₂) :=
  SOS.Psatz.add_mem_cone
    (SOS.Psatz.cone_mono le_rfl le_rfl (le_max_left d₁ d₂) ha)
    (SOS.Psatz.cone_mono le_rfl le_rfl (le_max_right d₁ d₂) hb)

private theorem cone_C_mul [IsOrderedRing R] {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {c : R} (hc : 0 ≤ c) {a : MvPolynomial σ R} (ha : a ∈ SOS.Psatz.cone I E d) :
    C c * a ∈ SOS.Psatz.cone I E d := by
  rw [← smul_eq_C_mul]
  exact SOS.Psatz.smul_mem_cone hc ha

private theorem formalIsProof_mem_cone [IsOrderedRing R]
    {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls) :
    ∀ qk ∈ ls, qk.2 ≤ d ∧ qk.1 ∈ SOS.Psatz.cone I E qk.2 := by
  refine LineProof.holds h
    (fun _ ⟨hf, heq, hd⟩ => ⟨hd, SOS.Psatz.mem_cone_of_mem_I hf heq.symm.le⟩)
    fun _ hr hp => ?_
  cases hr with
  | eqMul hg _ hd => exact ⟨hd, SOS.Psatz.mul_mem_cone_of_mem_E hg le_rfl⟩
  | const hc => exact ⟨Nat.zero_le d, SOS.Psatz.C_nonneg_mem_cone hc⟩
  | sq _ hd => exact ⟨hd, SOS.Psatz.sq_mem_cone le_rfl⟩
  | add a b k₁ k₂ =>
    exact ⟨max_le (hp (a, k₁) (by simp)).1 (hp (b, k₂) (by simp)).1,
      cone_add_max (hp (a, k₁) (by simp)).2 (hp (b, k₂) (by simp)).2⟩
  | smul hc a k => exact ⟨(hp (a, k) (by simp)).1, cone_C_mul hc (hp (a, k) (by simp)).2⟩
  | mul a b k₁ k₂ hk =>
    exact ⟨hk, SOS.Psatz.mul_mem_cone (hp (a, k₁) (by simp)).2 (hp (b, k₂) (by simp)).2⟩

private theorem FormalIsProof.add_list [IsOrderedRing R] {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (xs : List (MvPolynomial σ R × ℕ))
    (hxs : ∀ qk ∈ xs, ∃ ls, FormalIsProof I E d ls ∧ qk ∈ ls) :
    ∃ ls k, k ≤ d ∧ FormalIsProof I E d ls ∧ ((xs.map Prod.fst).sum, k) ∈ ls := by
  induction xs with
  | nil =>
    have h0 : FormalIsProof I E d [(C (0 : R), 0)] :=
      LineProof.step (R := formalRules I E d) .nil (.const le_rfl) (by simp)
    exact ⟨[(0, 0)], 0, Nat.zero_le d, by simpa using h0, by simp⟩
  | cons qk xs ih =>
    obtain ⟨ls₁, h₁, hm₁⟩ := hxs qk List.mem_cons_self
    obtain ⟨ls₂, k₂, hk₂, h₂, hm₂⟩ := ih fun qk' hqk' => hxs qk' (List.mem_cons_of_mem _ hqk')
    exact ⟨(qk.1 + (xs.map Prod.fst).sum, max qk.2 k₂) :: (ls₁ ++ ls₂),
      max qk.2 k₂, max_le (formalIsProof_mem_cone h₁ qk hm₁).1 hk₂,
      LineProof.step (h₁.append h₂) (.add qk.1 (xs.map Prod.fst).sum qk.2 k₂) (by simp [hm₁, hm₂]),
      List.mem_cons_self⟩

private theorem FormalIsProof.mul_factors {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (hacc : ℕ) (acc : MvPolynomial σ R) (ha : ∃ ls, FormalIsProof I E d ls ∧ (acc, hacc) ∈ ls) :
    ∀ fs : List (MvPolynomial σ R), (∀ f ∈ fs, f ∈ I) →
      hacc + (fs.map MvPolynomial.totalDegree).sum ≤ d →
      ∃ ls, FormalIsProof I E d ls ∧
        (acc * fs.prod, hacc + (fs.map MvPolynomial.totalDegree).sum) ∈ ls
  | [], _, _ => by simpa using ha
  | f :: fs, hfs, hdeg => by
    obtain ⟨ls, hls, hm⟩ := ha
    simp only [List.map_cons, List.sum_cons] at hdeg
    have hnext : ∃ ls', FormalIsProof I E d ls' ∧ (acc * f, hacc + f.totalDegree) ∈ ls' :=
      ⟨(acc * f, hacc + f.totalDegree) :: (f, f.totalDegree) :: ls,
        LineProof.step (hls.hyp ⟨hfs f List.mem_cons_self, rfl, by omega⟩)
          (.mul acc f hacc f.totalDegree (by omega)) (by simp [hm]),
        List.mem_cons_self⟩
    obtain ⟨ls', hls', hm'⟩ := FormalIsProof.mul_factors (hacc + f.totalDegree) (acc * f) hnext fs
      (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) (by omega)
    exact ⟨ls', hls', by simpa [List.prod_cons, List.map_cons, List.sum_cons, mul_assoc,
      add_assoc] using hm'⟩

private theorem FormalIsProof.of_summand {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (t : SOS.Psatz.Summand σ R) (hfac : ↑t.factors ⊆ I) (hw : 0 ≤ t.weight) (hdeg : t.degree ≤ d) :
    ∃ ls, FormalIsProof I E d ls ∧ (t.toPoly, t.degree) ∈ ls := by
  classical
  have hsum_deg : (t.factors.toList.map MvPolynomial.totalDegree).sum =
      ∑ f ∈ t.factors, f.totalDegree := Finset.sum_map_toList _ _
  rw [SOS.Psatz.Summand.degree_def] at hdeg
  obtain ⟨ls, hls, hm⟩ := FormalIsProof.mul_factors (2 * t.base.totalDegree) (t.base ^ 2)
    ⟨[(t.base ^ 2, 2 * t.base.totalDegree)],
      LineProof.step (R := formalRules I E d) .nil (.sq t.base (by omega)) (by simp),
      List.mem_cons_self⟩
    t.factors.toList (fun f hf => hfac (Finset.mem_toList.1 hf)) (by omega)
  have hdeg_eq : 2 * t.base.totalDegree + (t.factors.toList.map MvPolynomial.totalDegree).sum =
      t.degree := by rw [hsum_deg, SOS.Psatz.Summand.degree_def]
  have hpoly_eq : C t.weight * (t.base ^ 2 * t.factors.toList.prod) = t.toPoly := by
    rw [Finset.prod_toList, SOS.Psatz.Summand.toPoly_def, mul_assoc]
  refine ⟨(t.toPoly, t.degree) :: ls, ?_, List.mem_cons_self⟩
  rw [← hpoly_eq, ← hdeg_eq]
  exact LineProof.step hls (.smul hw _ _) fun _ hx => List.mem_singleton.1 hx ▸ hm

/-- **Exact degree equivalence (`FormalRefutable ↔ SOS.Psatz.RefutableInDegree`)**: when dynamic
multiplication tracks formal degree, dynamic and static Positivstellensatz refutability coincide at
every degree `d : ℕ`. -/
theorem formalRefutable_iff_static [IsOrderedRing R] (I E : Set (MvPolynomial σ R)) (d : ℕ) :
    FormalRefutable I E d ↔ SOS.Psatz.RefutableInDegree I E d := by
  classical
  refine ⟨fun ⟨_, k, hk, hls, hm⟩ => SOS.Psatz.neg_one_mem_cone_iff.1
      (SOS.Psatz.cone_mono le_rfl le_rfl hk (formalIsProof_mem_cone hls (-1, k) hm).2),
    fun h => ?_⟩
  obtain ⟨r⟩ := SOS.Psatz.refutableInDegree_iff.1 h
  let xs : List (MvPolynomial σ R × ℕ) :=
    (r.eqTerms.map fun q => (q.1 * q.2, (q.1 * q.2).totalDegree)) ++
      (r.summands.map fun t => (t.toPoly, t.degree))
  obtain ⟨ls, k, hk, hls, hm⟩ := FormalIsProof.add_list (I := I) (E := E) (d := d) xs
    fun qk hqk => by
      rcases List.mem_append.1 hqk with hq' | ht'
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
        exact ⟨[(q.1 * q.2, (q.1 * q.2).totalDegree)],
          LineProof.step (R := formalRules I E d) .nil
            (.eqMul (r.eqTerm_mem q hq) q.1 (r.totalDegree_eqTerm_le q hq)) (by simp),
          List.mem_cons_self⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
        exact FormalIsProof.of_summand t (r.factors_subset t ht) (r.weight_nonneg t ht)
          (r.degree_le t ht)
  have hsum : (xs.map Prod.fst).sum = -1 := by
    simpa [xs, List.map_append, List.map_map, Function.comp_def] using r.eq
  exact ⟨ls, k, hk, hls, hsum ▸ hm⟩

/-- **Static Positivstellensatz simulates into dynamic Positivstellensatz at equal degree `d`**
[GrigorievHirschPasechnik2002]: every static `SOS.Psatz.RefutableInDegree I E d` yields a
`DynamicPsatz.RefutableInDegree I E d`. -/
theorem _root_.Cslib.Logic.PL.SOS.Psatz.RefutableInDegree.toDynamicPsatz [IsOrderedRing R]
    {I E : Set (MvPolynomial σ R)} {d : ℕ} (h : SOS.Psatz.RefutableInDegree I E d) :
    RefutableInDegree I E d :=
  let ⟨ls, _, _, hls, hm⟩ := (formalRefutable_iff_static I E d).2 h
  ⟨ls.map Prod.fst, hls.toIsProof, List.mem_map_of_mem hm⟩

private theorem isProof_mem_cone [IsOrderedRing R] {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R)} (h : IsProof I E d ls) :
    ∀ p ∈ ls, ∃ dp, p ∈ SOS.Psatz.cone I E dp := by
  refine LineProof.holds h
    (fun f hf => ⟨f.totalDegree, SOS.Psatz.mem_cone_of_mem_I hf.1 le_rfl⟩) fun _ hr hp => ?_
  cases hr with
  | eqMul hg q _ => exact ⟨(q * _).totalDegree, SOS.Psatz.mul_mem_cone_of_mem_E hg le_rfl⟩
  | const hc => exact ⟨0, SOS.Psatz.C_nonneg_mem_cone hc⟩
  | sq s _ => exact ⟨2 * s.totalDegree, SOS.Psatz.sq_mem_cone le_rfl⟩
  | add a b =>
    obtain ⟨da, ha⟩ := hp a (by simp)
    obtain ⟨db, hb⟩ := hp b (by simp)
    exact ⟨max da db, cone_add_max ha hb⟩
  | smul hc a =>
    obtain ⟨da, ha⟩ := hp a (by simp)
    exact ⟨da, cone_C_mul hc ha⟩
  | @mul a b _ =>
    obtain ⟨da, ha⟩ := hp a (by simp)
    obtain ⟨db, hb⟩ := hp b (by simp)
    exact ⟨da + db, SOS.Psatz.mul_mem_cone ha hb⟩

/-- **Eventual equivalence between dynamic and static Positivstellensatz**
[GrigorievHirschPasechnik2002]: `(I, E)` admits a dynamic Positivstellensatz refutation of some
degree iff it admits a static `SOS.Psatz` refutation of some (possibly larger) degree. -/
theorem exists_refutableInDegree_iff_static [IsOrderedRing R]
    (I E : Set (MvPolynomial σ R)) :
    (∃ d, RefutableInDegree I E d) ↔ (∃ d, SOS.Psatz.RefutableInDegree I E d) :=
  ⟨fun ⟨_, _, hls, hneg⟩ =>
      let ⟨dp, hdp⟩ := isProof_mem_cone hls (-1) hneg
      ⟨dp, SOS.Psatz.neg_one_mem_cone_iff.1 hdp⟩,
    fun ⟨d, h⟩ => ⟨d, h.toDynamicPsatz⟩⟩

/-- Soundness of dynamic Positivstellensatz refutations for CNF formulas. -/
theorem not_satisfiable_of_refutableInDegree [DecidableEq σ] [IsStrictOrderedRing R]
    {φ : CNF σ} {d : ℕ}
    (h : RefutableInDegree (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial σ R))
      (SOS.Psatz.booleanAxioms σ R) d) :
    ¬ φ.Satisfiable :=
  (SOS.Psatz.exists_feasible_iff (R := R) φ).not.1 h.not_exists_eval

/-- **Degree-`2` refutation completeness of dynamic Positivstellensatz for CNFs**: via `Resolution
≤_p LS ≤_p DynamicPsatz (deg 2)`, every unsatisfiable CNF formula has a degree-`2` dynamic
Positivstellensatz refutation. -/
theorem refutableInDegree_two_iff_not_satisfiable [DecidableEq σ] [IsStrictOrderedRing R]
    (φ : CNF σ) :
    RefutableInDegree (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial σ R))
      (SOS.Psatz.booleanAxioms σ R) 2 ↔ ¬ φ.Satisfiable := by
  refine ⟨not_satisfiable_of_refutableInDegree, fun hunsat => ?_⟩
  obtain ⟨_, ls, hls, hneg, -⟩ :=
    (LS.exists_refutableInSize_iff_not_satisfiable (R := R) (k := .ls) rfl φ).2 hunsat
  obtain ⟨ls', hp', hmem, -⟩ := hls.toDynamicPsatz fun f hf =>
    (LS.Internal.cnfIneqs_totalDegree_le_one φ f hf).trans (by omega)
  refine ⟨ls', hp'.mono ?_ le_rfl, hmem _ hneg⟩
  rintro p (hp | ⟨v, rfl | rfl⟩)
  · exact hp
  · exact SOS.Psatz.X_mem_cnfIneqs φ v
  · exact SOS.Psatz.one_sub_X_mem_cnfIneqs φ v

section DynamicVsStaticSep

private noncomputable def sepF₁ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R := X 0 ^ 2 + X 0
private noncomputable def sepF₂ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R := -(X 0 ^ 2)
private noncomputable def sepF₃ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R := X 1 - 1
private noncomputable def sepF₄ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  -(X 0 * X 1) - 1
private noncomputable def sepI (R : Type*) [CommRing R] : Set (MvPolynomial (Fin 2) R) :=
  {sepF₁ R, sepF₂ R, sepF₃ R, sepF₄ R}

private noncomputable def sepD₁ (R : Type*) [CommRing R] (p : MvPolynomial (Fin 2) R) : R :=
  eval (0 : Fin 2 → R) (pderiv 1 p)

private noncomputable def sepD₁₁ (R : Type*) [CommRing R] (p : MvPolynomial (Fin 2) R) : R :=
  eval (0 : Fin 2 → R) (pderiv 1 (pderiv 1 p))

private noncomputable def sepD₀₁ (R : Type*) [CommRing R] (p : MvPolynomial (Fin 2) R) : R :=
  eval (0 : Fin 2 → R) (pderiv 0 (pderiv 1 p))

private theorem sepI_dynamicPsatz_two :
    RefutableInDegree (sepI R) ∅ 2 := by
  have ⟨hd1, hd2, hd3, hd4⟩ :
      (sepF₁ R).totalDegree ≤ 2 ∧ (sepF₂ R).totalDegree ≤ 2 ∧
      (sepF₃ R).totalDegree ≤ 1 ∧ (sepF₄ R).totalDegree ≤ 2 := by
    dsimp only [sepF₁, sepF₂, sepF₃, sepF₄]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> total_degree
  have h0 : IsProof (sepI R) ∅ 2 [sepF₂ R, sepF₁ R] :=
    (LineProof.nil (R := rules (sepI R) ∅ 2) (Γ := {f ∈ sepI R | f.totalDegree ≤ 2}) |>.hyp
      ⟨Or.inl rfl, hd1⟩).hyp ⟨Or.inr (Or.inl rfl), hd2⟩
  have h1 : IsProof (sepI R) ∅ 2 [X 0, sepF₂ R, sepF₁ R] := by
    have hadd : IsProof (sepI R) ∅ 2 [(sepF₁ R + sepF₂ R), sepF₂ R, sepF₁ R] :=
      LineProof.step h0 (.add (sepF₁ R) (sepF₂ R)) (by simp)
    simpa [sepF₁, sepF₂, add_assoc] using hadd
  have h2 := LineProof.step (h1.hyp ⟨Or.inr (Or.inr (Or.inl rfl)), hd3.trans (by omega)⟩)
    (.mul (Nat.add_le_add (totalDegree_X_le 0) hd3)) (by simp)
  have h3 := LineProof.step h2 (.add (X 0 * sepF₃ R) (X 0)) (by simp)
  have h4 := LineProof.step (h3.hyp ⟨Or.inr (Or.inr (Or.inr rfl)), hd4⟩)
    (.add (X 0 * sepF₃ R + X 0) (sepF₄ R)) (by simp)
  refine ⟨_, h4, ?_⟩
  rw [show (-1 : MvPolynomial (Fin 2) R) = (X 0 * sepF₃ R + X 0) + sepF₄ R by
    simp only [sepF₃, sepF₄]
    ring]
  exact List.mem_cons_self

omit [LinearOrder R] in
private theorem sepF_degrees [Nontrivial R] :
    (sepF₁ R).totalDegree = 2 ∧ (sepF₂ R).totalDegree = 2 ∧
      (sepF₃ R).totalDegree = 1 ∧ (sepF₄ R).totalDegree = 2 := by
  have hxy : (X 0 * X 1 : MvPolynomial (Fin 2) R).totalDegree = 2 := by
    rw [X, X, monomial_mul_monomial, one_mul, totalDegree_monomial _ one_ne_zero]
    simp [Finsupp.sum_add_index]
  refine ⟨?_, by simp [sepF₂, totalDegree_X_pow], ?_, ?_⟩
  · rw [sepF₁, totalDegree_add_eq_left_of_totalDegree_lt] <;>
      simp [totalDegree_X_pow, totalDegree_X]
  · rw [show sepF₃ R = X 1 + (-1) by simp [sepF₃, sub_eq_add_neg],
      totalDegree_add_eq_left_of_totalDegree_lt] <;> simp [totalDegree_X]
  · rw [show sepF₄ R = -(X 0 * X 1) + (-1) by simp [sepF₄, sub_eq_add_neg],
      totalDegree_add_eq_left_of_totalDegree_lt] <;> simp [hxy]

private theorem sepI_summand_singleton [IsStrictOrderedRing R]
    {t : SOS.Psatz.Summand (Fin 2) R} (hsub : ↑t.factors ⊆ sepI R) (hdeg : t.degree ≤ 2)
    {f : MvPolynomial (Fin 2) R} (hf : f ∈ t.factors) :
    ∃ c : R, 0 ≤ t.weight → 0 ≤ c ∧ t.toPoly = C c * f := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := sepF_degrees (R := R)
  rw [SOS.Psatz.Summand.degree_def] at hdeg
  have hpos (g : MvPolynomial (Fin 2) R) (hg : g ∈ t.factors) : 1 ≤ g.totalDegree := by
    rcases hsub hg with rfl | rfl | rfl | rfl <;> omega
  have hb0 : t.base.totalDegree = 0 := by
    have := Finset.single_le_sum (f := MvPolynomial.totalDegree) (fun _ _ => Nat.zero_le _) hf
    have := hpos f hf
    omega
  have hfeq : t.factors = {f} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hf, fun g hg => by_contra fun hne => ?_⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := MvPolynomial.totalDegree)
      (Finset.insert_subset hf (Finset.singleton_subset_iff.2 hg)) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hne)] at hsum
    rcases hsub hf with rfl | rfl | rfl | rfl <;> rcases hsub hg with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | omega
  set b₀ := t.base.coeff 0
  refine ⟨t.weight * b₀ ^ 2, fun hw => ⟨mul_nonneg hw (sq_nonneg _), ?_⟩⟩
  rw [SOS.Psatz.Summand.toPoly_def, hfeq, Finset.prod_singleton,
    totalDegree_eq_zero_iff_eq_C.1 hb0, ← map_pow, ← map_mul]

private structure SepSummandProps (p : MvPolynomial (Fin 2) R) : Prop where
  d11_nn : 0 ≤ sepD₁₁ R p
  d01_nonpos : sepD₁₁ R p = 0 → sepD₀₁ R p ≤ 0
  d1_nn : sepD₁₁ R p = 0 → 0 ≤ sepD₁ R p
  eval0_nn : sepD₁₁ R p = 0 → sepD₀₁ R p = 0 → sepD₁ R p = 0 → 0 ≤ eval (0 : Fin 2 → R) p

private theorem sepSummandProps_empty [IsStrictOrderedRing R]
    {t : SOS.Psatz.Summand (Fin 2) R} (hw : 0 ≤ t.weight) (hdeg : t.degree ≤ 2)
    (he : t.factors = ∅) : SepSummandProps t.toPoly := by
  rw [SOS.Psatz.Summand.degree_def, he, Finset.sum_empty, add_zero] at hdeg
  set c₀ := t.base.coeff 0
  set c₁ := t.base.coeff (Finsupp.single 0 1)
  set c₂ := t.base.coeff (Finsupp.single 1 1)
  have hbase : t.base = C c₀ + C c₁ * X 0 + C c₂ * X 1 := by
    have hlin := LS.Internal.eq_C_add_sum_C_mul_X_of_totalDegree_le_one (p := t.base) (by omega)
    rw [Fin.sum_univ_two] at hlin
    linear_combination hlin
  have hpoly : t.toPoly = C t.weight * (C c₀ + C c₁ * X 0 + C c₂ * X 1) ^ 2 := by
    rw [SOS.Psatz.Summand.toPoly_def, he, Finset.prod_empty, mul_one, hbase]
  have h01ne : (0 : Fin 2) ≠ 1 := by decide
  have h10ne : (1 : Fin 2) ≠ 0 := by decide
  have hp1 : pderiv 1 t.toPoly = C (2 * t.weight * c₂) * (C c₀ + C c₁ * X 0 + C c₂ * X 1) := by
    simp only [hpoly, pderiv_C_mul, pderiv_pow, map_add, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne h01ne, Nat.cast_ofNat, mul_zero, zero_add, mul_one, map_mul, map_ofNat]
    ring
  have h11 : sepD₁₁ R t.toPoly = 2 * t.weight * c₂ ^ 2 := by
    simp only [sepD₁₁, hp1, pderiv_C_mul, map_add, pderiv_C, pderiv_X_self, pderiv_X_of_ne h01ne,
      eval_mul, eval_C, mul_zero, zero_add, mul_one]
    ring
  have h01 : sepD₀₁ R t.toPoly = 2 * t.weight * c₁ * c₂ := by
    simp only [sepD₀₁, hp1, pderiv_C_mul, map_add, pderiv_C, pderiv_X_self, pderiv_X_of_ne h10ne,
      eval_mul, eval_C, mul_zero, zero_add, add_zero, mul_one]
    ring
  have h1 : sepD₁ R t.toPoly = 2 * t.weight * c₀ * c₂ := by
    simp only [sepD₁, hp1, map_mul, map_add, eval_C, eval_X, Pi.zero_apply, mul_zero, add_zero]
    ring
  have h2pos : (0 : R) < 2 := by linarith [zero_lt_one (α := R)]
  have hzero (hz : sepD₁₁ R t.toPoly = 0) : t.weight = 0 ∨ c₂ = 0 := by
    simpa [h11, h2pos.ne'] using hz
  refine ⟨h11 ▸ mul_nonneg (mul_nonneg h2pos.le hw) (sq_nonneg _),
    fun hz => by rcases hzero hz with h | h <;> simp [h01, h],
    fun hz => by rcases hzero hz with h | h <;> simp [h1, h],
    fun _ _ _ => by simpa [hpoly] using mul_nonneg hw (sq_nonneg _)⟩

private theorem sepSummandProps_singleton [IsStrictOrderedRing R]
    {f : MvPolynomial (Fin 2) R} (hf : f ∈ sepI R) {c : R} (hc : 0 ≤ c) :
    SepSummandProps (C c * f) := by
  have h01ne : (0 : Fin 2) ≠ 1 := by decide
  rcases hf with rfl | rfl | rfl | rfl
  · refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ _ _ => by simp [sepF₁]⟩ <;>
      simp [sepD₁₁, sepD₀₁, sepD₁, sepF₁, pderiv_X_of_ne h01ne]
  · refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ _ _ => by simp [sepF₂]⟩ <;>
      simp [sepD₁₁, sepD₀₁, sepD₁, sepF₂, pderiv_X_of_ne h01ne]
  · have hd1 : sepD₁ R (C c * sepF₃ R) = c := by simp [sepD₁, sepF₃]
    exact ⟨by simp [sepD₁₁, sepF₃], fun _ => by simp [sepD₀₁, sepF₃],
      fun _ => by simpa [hd1] using hc, fun _ _ h1z => by simp [sepF₃, hd1 ▸ h1z]⟩
  · have hd01 : sepD₀₁ R (C c * sepF₄ R) = -c := by simp [sepD₀₁, sepF₄, pderiv_X_of_ne h01ne]
    exact ⟨by simp [sepD₁₁, sepF₄, pderiv_X_of_ne h01ne], fun _ => by simpa [hd01] using hc,
      fun _ => by simp [sepD₁, sepF₄, pderiv_X_of_ne h01ne],
      fun _ h01z _ => by simp [sepF₄, neg_eq_zero.1 (hd01 ▸ h01z)]⟩

private theorem sepI_all_pderiv_zero [IsStrictOrderedRing R]
    {rs : List (SOS.Psatz.Summand (Fin 2) R)}
    (hsum : (rs.map SOS.Psatz.Summand.toPoly).sum = -1)
    (L : MvPolynomial (Fin 2) R →+ R) (hL : L (-1) = 0)
    (hnn : ∀ t ∈ rs, 0 ≤ L t.toPoly) : ∀ t ∈ rs, L t.toPoly = 0 := fun t ht =>
  List.all_zero_of_le_zero_le_of_sum_eq_zero (l := (rs.map SOS.Psatz.Summand.toPoly).map L)
    (fun _ ha => by
      obtain ⟨_, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hp
      exact hnn t' ht')
    (by rw [← map_list_sum, hsum, hL])
    (List.mem_map_of_mem (List.mem_map_of_mem ht))

private theorem sepI_not_static_two [IsStrictOrderedRing R] :
    ¬ SOS.Psatz.RefutableInDegree (sepI R) ∅ 2 := by
  classical
  intro hstatic
  obtain ⟨r⟩ := SOS.Psatz.refutableInDegree_iff.1 hstatic
  have hsum_eq : (r.summands.map SOS.Psatz.Summand.toPoly).sum = -1 := by
    have heq_nil : r.eqTerms = [] := by
      cases hq : r.eqTerms with
      | nil => rfl
      | cons q _ => exact False.elim (by simpa using r.eqTerm_mem q (hq ▸ List.mem_cons_self))
    simpa [heq_nil] using r.eq
  have hprops (t : SOS.Psatz.Summand (Fin 2) R) (ht : t ∈ r.summands) :
      SepSummandProps t.toPoly := by
    rcases t.factors.eq_empty_or_nonempty with he | ⟨f, hf⟩
    · exact sepSummandProps_empty (r.weight_nonneg t ht) (r.degree_le t ht) he
    · obtain ⟨c, hc⟩ := sepI_summand_singleton (r.factors_subset t ht) (r.degree_le t ht) hf
      obtain ⟨hcnn, hpoly⟩ := hc (r.weight_nonneg t ht)
      exact hpoly ▸ sepSummandProps_singleton (r.factors_subset t ht hf) hcnn
  have h11 := sepI_all_pderiv_zero hsum_eq
    ⟨⟨sepD₁₁ R, by simp [sepD₁₁]⟩, fun _ _ => by simp [sepD₁₁]⟩ (by simp [sepD₁₁])
    fun t ht => (hprops t ht).d11_nn
  have h01 : ∀ t ∈ r.summands, sepD₀₁ R t.toPoly = 0 := fun t ht =>
    neg_eq_zero.1 <| sepI_all_pderiv_zero hsum_eq
      ⟨⟨fun p => -sepD₀₁ R p, by simp [sepD₀₁]⟩, fun _ _ => by simp [sepD₀₁, add_comm]⟩
      (by simp [sepD₀₁])
      (fun t' ht' => neg_nonneg.2 ((hprops t' ht').d01_nonpos (h11 t' ht'))) t ht
  have h1 := sepI_all_pderiv_zero hsum_eq
    ⟨⟨sepD₁ R, by simp [sepD₁]⟩, fun _ _ => by simp [sepD₁]⟩ (by simp [sepD₁])
    fun t ht => (hprops t ht).d1_nn (h11 t ht)
  have heval_sum : 0 ≤ eval (0 : Fin 2 → R) (r.summands.map SOS.Psatz.Summand.toPoly).sum := by
    rw [map_list_sum]
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨_, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    exact (hprops t ht).eval0_nn (h11 t ht) (h01 t ht) (h1 t ht)
  linarith [zero_lt_one (α := R), show (0 : R) ≤ -1 by simpa [hsum_eq] using heval_sum]

end DynamicVsStaticSep

/-- **Fixed-degree separation (`StaticPsatz (deg 2) ⊊ DynamicPsatz (deg 2)`)** over every strictly
ordered commutative ring `R`: cancelling quadratic terms dynamically (`(X₀² + X₀) + (-X₀²) = X₀`)
lets degree-`2` dynamic Positivstellensatz refute `{X₀² + X₀, -X₀², X₁ - 1, -(X₀ X₁) - 1}` via
`X₀ (X₁ - 1) + X₀ + (-(X₀ X₁) - 1) = -1`, whereas static degree-`2` Positivstellensatz cannot
refute it. -/
theorem exists_dynamicPsatz_two_and_not_static_two [IsStrictOrderedRing R] :
    ∃ I : Set (MvPolynomial (Fin 2) R),
      RefutableInDegree I ∅ 2 ∧ ¬ SOS.Psatz.RefutableInDegree I ∅ 2 :=
  ⟨sepI R, sepI_dynamicPsatz_two, sepI_not_static_two⟩

/-- **Unconditional `Ω(n)` formal-degree lower bound for formal-degree dynamic Positivstellensatz**
on constant-width expander Tseitin parity systems (transferred from static `SOS.Psatz` via
`formalRefutable_iff_static`; see `## Scope` for the distinction from total-degree
`DynamicPsatz.RefutableInDegree`): for every `n ≥ 2` there is an unsatisfiable `120`-bounded-width
parity system on `n` equations whose `DynamicPsatz.FormalRefutable` refutation over every strictly
ordered commutative ring requires formal degree at least `n / 18000`. -/
theorem exists_forall_dynamicPsatz_formalRefutable_le.{u} :
    ∀ n ≥ 2, ∃ m ≤ 120 * n, ∃ P : ParitySystem (Fin m),
      P.length = n ∧ (∀ e ∈ P, #e.vars ≤ 120) ∧ (∀ a, ¬ P.Holds a) ∧
      ∀ (R : Type u) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (d : ℕ),
        FormalRefutable (∅ : Set (MvPolynomial (Fin m) R)) {g | g ∈ P.toPolys R} d →
          n ≤ 18000 * d := by
  intro n hn
  obtain ⟨m, hm, P, hlen, hvars, hunsat, hbound⟩ :=
    ParitySystem.exists_forall_sos_refutableInDegree_le n hn
  exact ⟨m, hm, P, hlen, hvars, hunsat, fun R _ _ _ d hdyn =>
    hbound R d (SOS.Psatz.refutableInDegree_empty_iff.1
      ((formalRefutable_iff_static _ _ d).1 hdyn))⟩

end Cslib.Logic.PL.DynamicPsatz
