/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Basic
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Parity
import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Internal
import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Resolution
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.TseitinExpander
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.PDeriv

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
    IsProof I₂ E d₂ ls :=
  (h.mono_rules (R' := rules I₂ E d₂) fun _ => fun
    | Rule.eqMul hg q hq => Rule.eqMul hg q (hq.trans hd)
    | Rule.const hc => Rule.const hc
    | Rule.sq s hs => Rule.sq s (hs.trans hd)
    | Rule.add p q => Rule.add p q
    | Rule.smul hc p => Rule.smul hc p
    | Rule.mul hq => Rule.mul (hq.trans hd)).mono_hyp fun _ hf => ⟨hI hf.1, hf.2.trans hd⟩

/-- Every line of a degree-`d` dynamic Positivstellensatz proof has total degree at most `d`. -/
theorem IsProof.totalDegree_le {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R)} (h : IsProof I E d ls) :
    ∀ p ∈ ls, p.totalDegree ≤ d :=
  h.holds (fun _ hf => hf.2) fun _ hr hp => by
    cases hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hp <;> dsimp only <;> total_degree

/-- **Soundness of dynamic Positivstellensatz:** every line evaluates to `≥ 0` at every common
solution of `(I, E)` over an ordered commutative ring. -/
theorem IsProof.eval_nonneg [IsOrderedRing R] {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R)} (h : IsProof I E d ls)
    {x : σ → R} (hI : ∀ f ∈ I, 0 ≤ eval x f) (hE : ∀ g ∈ E, eval x g = 0) :
    ∀ p ∈ ls, 0 ≤ eval x p :=
  h.holds (fun f hf => hI f hf.1) fun _ hr hp => by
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
    ¬ ∃ x : σ → R, (∀ f ∈ I, 0 ≤ eval x f) ∧ ∀ g ∈ E, eval x g = 0 :=
  fun ⟨_, hI, hE⟩ =>
    let ⟨_, hp, hneg⟩ := h
    (neg_lt_zero.2 (zero_lt_one (α := R))).not_ge (by simpa using hp.eval_nonneg hI hE _ hneg)

/-- Monotonicity of `DynamicPsatz.IsProof` in the degree bound `d₁ ≤ d₂`. -/
theorem IsProof.mono_degree {I E : Set (MvPolynomial σ R)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {ls : List (MvPolynomial σ R)} (h : IsProof I E d₁ ls) : IsProof I E d₂ ls :=
  h.mono Set.Subset.rfl hd

private theorem lsRule_toDynamicPsatz {k : LS.Variant} {Γ : Set (MvPolynomial σ R)}
    {r : LineRule (MvPolynomial σ R)} (hr : LS.Rule k σ R r) :
    let I' := Γ ∪ {p | ∃ v : σ, p = X v ∨ p = 1 - X v}
    let E' := SOS.Psatz.booleanAxioms σ R
    let Γ₀ := {f | f ∈ I' ∧ f.totalDegree ≤ 2} ∪ {y | y ∈ r.premises.map id}
    ∃ m, LineProof (rules I' E' 2) Γ₀ m ∧ r.concl ∈ m ∧ m.length ≤ 3 := by
  intro I' E' Γ₀
  have hprem {x} (hx : x ∈ r.premises) : x ∈ Γ₀ := Or.inr (List.mem_map_of_mem (f := id) hx)
  have hmk {p m} (h : LineProof (rules I' E' 2) Γ₀ (p :: m)) (hl : m.length ≤ 2 := by simp) :
      ∃ m', LineProof (rules I' E' 2) Γ₀ m' ∧ p ∈ m' ∧ m'.length ≤ 3 :=
    ⟨_, h, List.mem_cons_self, Nat.succ_le_succ hl⟩
  have hmul {f p} (hfI : f ∈ I') (hf : f.totalDegree ≤ 1) (hp : p.totalDegree ≤ 1)
      (hm : p ∈ r.premises) :=
    hmk (((LineProof.nil.hyp (Or.inl ⟨hfI, hf.trans (by omega)⟩)).hyp (hprem hm)).step
      (R := rules I' E' 2) (.mul (p := f) (q := p) (by omega)) (by simp))
  have hstep {p} (hr : Rule I' E' 2 ⟨[], p⟩) := hmk (.step .nil hr (by simp))
  cases hr with
  | nonneg v =>
    exact hmk (.hyp .nil (Or.inl ⟨Or.inr ⟨v, Or.inl rfl⟩,
      (totalDegree_X_le v).trans (by decide)⟩))
  | leOne v =>
    exact hmk (.hyp .nil (Or.inl ⟨Or.inr ⟨v, Or.inr rfl⟩,
      (totalDegree_one_sub_X_le v).trans (by decide)⟩))
  | const hc => exact hstep (.const hc)
  | boolPos _ v =>
    simpa using hstep (.eqMul (SOS.Psatz.X_sq_sub_X_mem_booleanAxioms v) 1 (by total_degree))
  | boolNeg _ v =>
    simpa [neg_sub] using
      hstep (.eqMul (SOS.Psatz.X_sq_sub_X_mem_booleanAxioms v) (-1) (by total_degree))
  | @sq _ _ s hc hs =>
    exact hmk ((LineProof.step (R := rules I' E' 2) .nil (.sq s (by omega)) (by simp)).step
      (r := ⟨[s ^ 2], C _ * s ^ 2⟩) (.smul hc (s ^ 2)) (by simp))
  | add p q =>
    exact hmk (.step (.hyp (.hyp .nil (hprem List.mem_cons_self))
      (hprem (List.mem_cons_of_mem _ List.mem_cons_self))) (.add p q) (by simp [or_comm]))
  | @smul _ hc p => exact hmk (.step (.hyp .nil (hprem List.mem_cons_self)) (.smul hc p) (by simp))
  | @mulX v _ hp => exact hmul (Or.inr ⟨v, Or.inl rfl⟩) (totalDegree_X_le v) hp List.mem_cons_self
  | @mulOneSubX v _ hp =>
    exact hmul (Or.inr ⟨v, Or.inr rfl⟩) (totalDegree_one_sub_X_le v) hp List.mem_cons_self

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
      (SOS.Psatz.booleanAxioms σ R) 2 (3 * s) :=
  let ⟨_, hp, hneg, hlen⟩ := h
  let ⟨ls', hp', hmem, hlen'⟩ := hp.toDynamicPsatz hΓ
  ⟨ls', hp', hmem _ hneg, hlen'.trans (Nat.mul_le_mul_left 3 hlen)⟩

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
    ∀ qk ∈ ls, qk.1.totalDegree ≤ qk.2 :=
  h.holds (fun _ ⟨_, heq, _⟩ => heq.symm.le) fun _ hr hp => by
    cases hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hp <;> dsimp only <;> total_degree

private theorem FormalIsProof.toIsProof {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls) :
    IsProof I E d (ls.map Prod.fst) := by
  induction h with
  | nil => exact .nil
  | hyp _ hx ih => exact ih.hyp ⟨hx.1, hx.2.1 ▸ hx.2.2⟩
  | @step ls _ hls hr hprem ih =>
    have hm {a k} (h : (a, k) ∈ ls) : a ∈ ls.map Prod.fst := List.mem_map_of_mem h
    cases hr with
    | eqMul hg q hd => exact ih.step (.eqMul hg q hd) (by simp)
    | const hc => exact ih.step (.const hc) (by simp)
    | sq s hd => exact ih.step (.sq s hd) (by simp)
    | add a b k₁ k₂ =>
      exact ih.step (.add a b) fun _ h => (List.mem_pair.1 h).elim
        (· ▸ hm (hprem (a, k₁) (by simp))) (· ▸ hm (hprem (b, k₂) (by simp)))
    | smul hc a k =>
      exact ih.step (.smul hc a) fun _ h => List.mem_singleton.1 h ▸ hm (hprem (a, k) (by simp))
    | mul a b k₁ k₂ hk =>
      have ha := hprem (a, k₁) (by simp)
      have hb := hprem (b, k₂) (by simp)
      exact ih.step (.mul <| (Nat.add_le_add (FormalIsProof.totalDegree_le_snd hls _ ha)
        (FormalIsProof.totalDegree_le_snd hls _ hb)).trans hk)
        fun _ h => (List.mem_pair.1 h).elim (· ▸ hm ha) (· ▸ hm hb)

private theorem cone_add_max {I E : Set (MvPolynomial σ R)}
    {a b : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (ha : a ∈ SOS.Psatz.cone I E d₁) (hb : b ∈ SOS.Psatz.cone I E d₂) :
    a + b ∈ SOS.Psatz.cone I E (max d₁ d₂) :=
  SOS.Psatz.add_mem_cone
    (SOS.Psatz.cone_mono le_rfl le_rfl (le_max_left d₁ d₂) ha)
    (SOS.Psatz.cone_mono le_rfl le_rfl (le_max_right d₁ d₂) hb)

private theorem cone_C_mul [IsOrderedRing R] {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {c : R} (hc : 0 ≤ c) {a : MvPolynomial σ R} (ha : a ∈ SOS.Psatz.cone I E d) :
    C c * a ∈ SOS.Psatz.cone I E d :=
  smul_eq_C_mul a c ▸ SOS.Psatz.smul_mem_cone hc ha

private theorem formalIsProof_mem_cone [IsOrderedRing R]
    {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {ls : List (MvPolynomial σ R × ℕ)} (h : FormalIsProof I E d ls) :
    ∀ qk ∈ ls, qk.2 ≤ d ∧ qk.1 ∈ SOS.Psatz.cone I E qk.2 :=
  h.holds (fun _ ⟨hf, heq, hd⟩ => ⟨hd, SOS.Psatz.mem_cone_of_mem_I hf heq.symm.le⟩)
    fun _ hr hp => by
      cases hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hp
      · exact ⟨‹_›, SOS.Psatz.mul_mem_cone_of_mem_E ‹_› le_rfl⟩
      · exact ⟨Nat.zero_le d, SOS.Psatz.C_nonneg_mem_cone ‹_›⟩
      · exact ⟨‹_›, SOS.Psatz.sq_mem_cone le_rfl⟩
      · exact ⟨max_le hp.1.1 hp.2.1, cone_add_max hp.1.2 hp.2.2⟩
      · exact ⟨hp.1, cone_C_mul ‹_› hp.2⟩
      · exact ⟨‹_›, SOS.Psatz.mul_mem_cone hp.1.2 hp.2.2⟩

private theorem FormalIsProof.add_list {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (xs : List (MvPolynomial σ R × ℕ))
    (hxs : ∀ qk ∈ xs, qk.2 ≤ d ∧ ∃ ls, FormalIsProof I E d ls ∧ qk ∈ ls) :
    ∃ ls k, k ≤ d ∧ FormalIsProof I E d ls ∧ ((xs.map Prod.fst).sum, k) ∈ ls := by
  induction xs with
  | nil =>
    exact ⟨[(0, 0)], 0, Nat.zero_le d,
      by simpa [FormalIsProof] using
        LineProof.step (R := formalRules I E d) .nil (.const le_rfl) (by simp),
      by simp⟩
  | cons qk xs ih =>
    obtain ⟨hk₁, ls₁, h₁, hm₁⟩ := hxs qk List.mem_cons_self
    obtain ⟨ls₂, k₂, hk₂, h₂, hm₂⟩ := ih fun qk' hqk' => hxs qk' (List.mem_cons_of_mem _ hqk')
    exact ⟨_, max qk.2 k₂, max_le hk₁ hk₂,
      (h₁.append h₂).step (.add qk.1 (xs.map Prod.fst).sum qk.2 k₂) (by simp [hm₁, hm₂]),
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
    obtain ⟨ls', hls', hm'⟩ := FormalIsProof.mul_factors (hacc + f.totalDegree) (acc * f)
      ⟨_, (hls.hyp (x := (f, f.totalDegree)) ⟨hfs f List.mem_cons_self, rfl, by omega⟩).step
        (.mul acc f hacc f.totalDegree (by omega)) (by simp [hm]), List.mem_cons_self⟩
      fs (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) (by omega)
    exact ⟨ls', hls', by simpa [mul_assoc, add_assoc] using hm'⟩

private theorem FormalIsProof.of_summand {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (t : SOS.Psatz.Summand σ R) (hfac : ↑t.factors ⊆ I) (hw : 0 ≤ t.weight) (hdeg : t.degree ≤ d) :
    ∃ ls, FormalIsProof I E d ls ∧ (t.toPoly, t.degree) ∈ ls := by
  classical
  have hdeg' : 2 * t.base.totalDegree + (t.factors.toList.map MvPolynomial.totalDegree).sum =
      t.degree := by rw [Finset.sum_map_toList, SOS.Psatz.Summand.degree_def]
  obtain ⟨ls, hls, hm⟩ := FormalIsProof.mul_factors (2 * t.base.totalDegree) (t.base ^ 2)
    ⟨_, LineProof.step (R := formalRules I E d) .nil (.sq t.base (by omega)) (by simp),
      List.mem_cons_self⟩
    t.factors.toList (fun f hf => hfac (Finset.mem_toList.1 hf)) (by omega)
  rw [← show C t.weight * (t.base ^ 2 * t.factors.toList.prod) = t.toPoly by
    rw [Finset.prod_toList, SOS.Psatz.Summand.toPoly_def, mul_assoc], ← hdeg']
  exact ⟨_, hls.step (.smul hw _ _) (fun _ hx => List.mem_singleton.1 hx ▸ hm), List.mem_cons_self⟩

/-- **Exact degree equivalence (`FormalRefutable ↔ SOS.Psatz.RefutableInDegree`)**: when dynamic
multiplication tracks formal degree, dynamic and static Positivstellensatz refutability coincide at
every degree `d : ℕ`. -/
theorem formalRefutable_iff_static [IsOrderedRing R] (I E : Set (MvPolynomial σ R)) (d : ℕ) :
    FormalRefutable I E d ↔ SOS.Psatz.RefutableInDegree I E d := by
  classical
  refine ⟨fun ⟨_, _, hk, hls, hm⟩ => SOS.Psatz.neg_one_mem_cone_iff.1
      (SOS.Psatz.cone_mono le_rfl le_rfl hk (formalIsProof_mem_cone hls _ hm).2),
    fun h => ?_⟩
  obtain ⟨r⟩ := SOS.Psatz.refutableInDegree_iff.1 h
  let xs : List (MvPolynomial σ R × ℕ) :=
    (r.eqTerms.map fun q => (q.1 * q.2, (q.1 * q.2).totalDegree)) ++
      (r.summands.map fun t => (t.toPoly, t.degree))
  obtain ⟨ls, k, hk, hls, hm⟩ :=
    FormalIsProof.add_list (I := I) (E := E) (d := d) xs fun qk hqk => by
    rcases List.mem_append.1 hqk with h | h <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    · exact ⟨r.totalDegree_eqTerm_le x hx, _, LineProof.step (R := formalRules I E d) .nil
        (.eqMul (r.eqTerm_mem x hx) x.1 (r.totalDegree_eqTerm_le x hx)) (by simp),
        List.mem_cons_self⟩
    · exact ⟨r.degree_le x hx,
        FormalIsProof.of_summand x (r.factors_subset x hx) (r.weight_nonneg x hx)
          (r.degree_le x hx)⟩
  exact ⟨ls, k, hk, hls,
    (by simpa [xs, List.map_append, List.map_map, Function.comp_def] using r.eq :
      (xs.map Prod.fst).sum = -1) ▸ hm⟩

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
    ∀ p ∈ ls, ∃ dp, p ∈ SOS.Psatz.cone I E dp :=
  h.holds (fun f hf => ⟨f.totalDegree, SOS.Psatz.mem_cone_of_mem_I hf.1 le_rfl⟩) fun _ hr hp => by
    cases hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hp
    · exact ⟨_, SOS.Psatz.mul_mem_cone_of_mem_E ‹_› le_rfl⟩
    · exact ⟨0, SOS.Psatz.C_nonneg_mem_cone ‹_›⟩
    · exact ⟨_, SOS.Psatz.sq_mem_cone le_rfl⟩
    · exact ⟨_, cone_add_max hp.1.choose_spec hp.2.choose_spec⟩
    · exact ⟨_, cone_C_mul ‹_› hp.choose_spec⟩
    · exact ⟨_, SOS.Psatz.mul_mem_cone hp.1.choose_spec hp.2.choose_spec⟩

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
  obtain ⟨_, _, hls, hneg, -⟩ :=
    (LS.exists_refutableInSize_iff_not_satisfiable (R := R) (k := .ls) rfl φ).2 hunsat
  obtain ⟨ls', hp', hmem, -⟩ := hls.toDynamicPsatz fun f hf =>
    (LS.Internal.cnfIneqs_totalDegree_le_one φ f hf).trans (by omega)
  refine ⟨ls', hp'.mono ?_ le_rfl, hmem _ hneg⟩
  rintro _ (hp | ⟨v, rfl | rfl⟩)
  exacts [hp, SOS.Psatz.X_mem_cnfIneqs φ v, SOS.Psatz.one_sub_X_mem_cnfIneqs φ v]

section DynamicVsStaticSep

private noncomputable def sepF₁ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R := X 0 ^ 2 + X 0
private noncomputable def sepF₂ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R := -(X 0 ^ 2)
private noncomputable def sepF₃ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R := X 1 - 1
private noncomputable def sepF₄ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  -(X 0 * X 1) - 1
private noncomputable def sepI (R : Type*) [CommRing R] : Set (MvPolynomial (Fin 2) R) :=
  {sepF₁ R, sepF₂ R, sepF₃ R, sepF₄ R}

private noncomputable def sepD₁ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R →+ R :=
  (eval (0 : Fin 2 → R)).toAddMonoidHom.comp (pderiv 1).toAddMonoidHom

private noncomputable def sepD₁₁ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R →+ R :=
  (sepD₁ R).comp (pderiv 1).toAddMonoidHom

private noncomputable def sepD₀₁ (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R →+ R :=
  ((eval (0 : Fin 2 → R)).toAddMonoidHom.comp (pderiv 0).toAddMonoidHom).comp
    (pderiv 1).toAddMonoidHom

private theorem sepI_dynamicPsatz_two :
    RefutableInDegree (sepI R) ∅ 2 := by
  have h1 : IsProof (sepI R) ∅ 2 [X 0, sepF₂ R, sepF₁ R] := by
    rw [show (X 0 : MvPolynomial (Fin 2) R) = sepF₁ R + sepF₂ R by
      rw [sepF₁, sepF₂, add_comm (X 0 ^ 2), add_neg_cancel_right]]
    exact ((LineProof.nil (R := rules (sepI R) ∅ 2) (Γ := {f ∈ sepI R | f.totalDegree ≤ 2}) |>.hyp
      ⟨Or.inl rfl, by total_degree [sepF₁]⟩).hyp
      ⟨Or.inr (Or.inl rfl), by total_degree [sepF₂]⟩).step (.add (sepF₁ R) (sepF₂ R)) (by simp)
  have hd3 : (sepF₃ R).totalDegree ≤ 1 := by total_degree [sepF₃]
  refine ⟨_, ((((h1.hyp ⟨Or.inr (Or.inr (Or.inl rfl)), hd3.trans (by omega)⟩).step
    (.mul (p := X 0) (q := sepF₃ R) (Nat.add_le_add (totalDegree_X_le 0) hd3)) (by simp)).step
    (.add (X 0 * sepF₃ R) (X 0)) (by simp)).hyp
    ⟨Or.inr (Or.inr (Or.inr rfl)), by total_degree [sepF₄]⟩).step
    (.add (X 0 * sepF₃ R + X 0) (sepF₄ R)) (by simp), ?_⟩
  exact (show (-1 : MvPolynomial (Fin 2) R) = (X 0 * sepF₃ R + X 0) + sepF₄ R by
    simp [sepF₃, sepF₄, sub_eq_add_neg, mul_add, ← add_assoc]).symm ▸ List.mem_cons_self

omit [LinearOrder R] in
private theorem sepF_degrees [Nontrivial R] :
    (sepF₁ R).totalDegree = 2 ∧ (sepF₂ R).totalDegree = 2 ∧
      (sepF₃ R).totalDegree = 1 ∧ (sepF₄ R).totalDegree = 2 := by
  have hxy : (X 0 * X 1 : MvPolynomial (Fin 2) R).totalDegree = 2 := by
    simp [X, monomial_mul_monomial, totalDegree_monomial, Finsupp.sum_add_index]
  refine ⟨?_, by simp [sepF₂, totalDegree_X_pow], ?_, ?_⟩
  · rw [sepF₁, totalDegree_add_eq_left_of_totalDegree_lt] <;> simp [totalDegree_X_pow]
  · rw [sepF₃, sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt] <;> simp
  · rw [sepF₄, sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt] <;> simp [hxy]

private theorem sepI_summand_singleton [IsOrderedRing R] [Nontrivial R]
    {t : SOS.Psatz.Summand (Fin 2) R} (hsub : ↑t.factors ⊆ sepI R) (hw : 0 ≤ t.weight)
    (hdeg : t.degree ≤ 2) {f : MvPolynomial (Fin 2) R} (hf : f ∈ t.factors) :
    ∃ c : R, 0 ≤ c ∧ t.toPoly = C c * f := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := sepF_degrees (R := R)
  rw [SOS.Psatz.Summand.degree_def] at hdeg
  have hle := Finset.single_le_sum (f := MvPolynomial.totalDegree) (fun _ _ => Nat.zero_le _) hf
  have hb0 : t.base.totalDegree = 0 := by rcases hsub hf with rfl | rfl | rfl | rfl <;> omega
  have hfeq : t.factors = {f} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨hf, fun g hg => by_contra fun hne => by
    have hsum : f.totalDegree + g.totalDegree ≤ ∑ p ∈ t.factors, p.totalDegree := by
      rw [← Finset.sum_pair (Ne.symm hne)]
      exact Finset.sum_le_sum_of_subset (Finset.insert_subset hf (Finset.singleton_subset_iff.2 hg))
    rcases hsub hf with rfl | rfl | rfl | rfl <;> rcases hsub hg with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | omega⟩
  set b₀ := t.base.coeff 0
  refine ⟨t.weight * b₀ ^ 2, mul_nonneg hw (sq_nonneg _), ?_⟩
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
  have hpoly : t.toPoly = C t.weight * t.base ^ 2 := by
    rw [SOS.Psatz.Summand.toPoly_def, he, Finset.prod_empty, mul_one]
  set c₂ := t.base.coeff (Finsupp.single 1 1)
  have hdb : pderiv 1 t.base = C c₂ := by
    rw [show t.base = _ from
      LS.Internal.eq_C_add_sum_C_mul_X_of_totalDegree_le_one (p := t.base) (by omega)]
    simp [Fin.sum_univ_two, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), c₂]
  have hp1 : pderiv 1 t.toPoly = C (2 * t.weight * c₂) * t.base := by
    simp [hpoly, hdb, map_ofNat, mul_comm, mul_left_comm, mul_assoc]
  have h11 : sepD₁₁ R t.toPoly = 2 * t.weight * c₂ ^ 2 := by
    simp [sepD₁₁, sepD₁, hp1, hdb, sq, mul_assoc]
  have hp1z (hz : sepD₁₁ R t.toPoly = 0) : pderiv 1 t.toPoly = 0 := by
    rcases (by simpa [h11, two_pos.ne'] using hz : t.weight = 0 ∨ c₂ = 0) with h | h <;>
      simp [hp1, h]
  exact ⟨h11 ▸ mul_nonneg (mul_nonneg two_pos.le hw) (sq_nonneg _),
    fun hz => by simp [sepD₀₁, hp1z hz], fun hz => by simp [sepD₁, hp1z hz],
    fun _ _ _ => by simpa [hpoly] using mul_nonneg hw (sq_nonneg _)⟩

private theorem sepSummandProps_singleton [IsOrderedAddMonoid R]
    {f : MvPolynomial (Fin 2) R} (hf : f ∈ sepI R) {c : R} (hc : 0 ≤ c) :
    SepSummandProps (C c * f) := by
  have h01ne : (0 : Fin 2) ≠ 1 := by decide
  rcases hf with rfl | rfl | rfl | rfl
  · refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ _ _ => by simp [sepF₁]⟩ <;>
      simp [sepD₁₁, sepD₀₁, sepD₁, sepF₁, pderiv_X_of_ne h01ne]
  · refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ _ _ => by simp [sepF₂]⟩ <;>
      simp [sepD₁₁, sepD₀₁, sepD₁, sepF₂, pderiv_X_of_ne h01ne]
  · have hd1 : sepD₁ R (C c * sepF₃ R) = c := by simp [sepD₁, sepF₃]
    exact ⟨by simp [sepD₁₁, sepD₁, sepF₃], fun _ => by simp [sepD₀₁, sepF₃],
      fun _ => by simpa [hd1] using hc, fun _ _ h1z => by simp [sepF₃, hd1 ▸ h1z]⟩
  · have hd01 : sepD₀₁ R (C c * sepF₄ R) = -c := by simp [sepD₀₁, sepF₄, pderiv_X_of_ne h01ne]
    exact ⟨by simp [sepD₁₁, sepD₁, sepF₄, pderiv_X_of_ne h01ne],
      fun _ => by simpa [hd01] using hc,
      fun _ => by simp [sepD₁, sepF₄, pderiv_X_of_ne h01ne],
      fun _ h01z _ => by simp [sepF₄, neg_eq_zero.1 (hd01 ▸ h01z)]⟩

private theorem sepI_all_pderiv_zero [IsOrderedAddMonoid R]
    {rs : List (SOS.Psatz.Summand (Fin 2) R)}
    (hsum : (rs.map SOS.Psatz.Summand.toPoly).sum = -1)
    (L : MvPolynomial (Fin 2) R →+ R) (hL : L (-1) = 0)
    (hnn : ∀ t ∈ rs, 0 ≤ L t.toPoly) : ∀ t ∈ rs, L t.toPoly = 0 := fun t ht =>
  List.all_zero_of_le_zero_le_of_sum_eq_zero (l := rs.map (L ∘ SOS.Psatz.Summand.toPoly))
    (by simpa using hnn) (by rw [← List.map_map, ← map_list_sum, hsum, hL])
    (List.mem_map_of_mem ht)

private theorem sepI_not_static_two [IsStrictOrderedRing R] :
    ¬ SOS.Psatz.RefutableInDegree (sepI R) ∅ 2 := fun hstatic => by
  classical
  obtain ⟨r⟩ := SOS.Psatz.refutableInDegree_iff.1 hstatic
  have hsum_eq : (r.summands.map SOS.Psatz.Summand.toPoly).sum = -1 := by
    simpa [List.eq_nil_iff_forall_not_mem.2 fun q hq => r.eqTerm_mem q hq] using r.eq
  have hprops {t} (ht : t ∈ r.summands) : SepSummandProps t.toPoly :=
    t.factors.eq_empty_or_nonempty.elim
      (sepSummandProps_empty (r.weight_nonneg t ht) (r.degree_le t ht))
      fun ⟨_, hf⟩ =>
        let ⟨_, hcnn, hpoly⟩ :=
          sepI_summand_singleton (r.factors_subset t ht) (r.weight_nonneg t ht)
            (r.degree_le t ht) hf
        hpoly ▸ sepSummandProps_singleton (r.factors_subset t ht hf) hcnn
  have h11 := sepI_all_pderiv_zero hsum_eq (sepD₁₁ R) (by simp [sepD₁₁, sepD₁])
    fun t ht => (hprops ht).d11_nn
  have h01 : ∀ t ∈ r.summands, sepD₀₁ R t.toPoly = 0 := fun t ht => neg_eq_zero.1 <|
    sepI_all_pderiv_zero hsum_eq (-sepD₀₁ R) (by simp [sepD₀₁])
      (fun t' ht' => neg_nonneg.2 ((hprops ht').d01_nonpos (h11 t' ht'))) t ht
  have h1 := sepI_all_pderiv_zero hsum_eq (sepD₁ R) (by simp [sepD₁])
    fun t ht => (hprops ht).d1_nn (h11 t ht)
  refine (neg_lt_zero.2 (zero_lt_one (α := R))).not_ge ?_
  rw [← map_one (eval (0 : Fin 2 → R)), ← map_neg, ← hsum_eq, map_list_sum, List.map_map]
  exact List.sum_nonneg <| by
    simpa using fun t ht => (hprops ht).eval0_nn (h11 t ht) (h01 t ht) (h1 t ht)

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
          n ≤ 18000 * d := fun n hn =>
  let ⟨m, hm, P, hlen, hvars, hunsat, hbound⟩ :=
    ParitySystem.exists_forall_sos_refutableInDegree_le n hn
  ⟨m, hm, P, hlen, hvars, hunsat, fun R _ _ _ d hdyn =>
    hbound R d (SOS.Psatz.refutableInDegree_empty_iff.1
      ((formalRefutable_iff_static _ _ d).1 hdyn))⟩

end Cslib.Logic.PL.DynamicPsatz
