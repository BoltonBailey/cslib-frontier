/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.LineProof
import Mathlib.Tactic.Linarith

/-!
# Lovász–Schrijver Lift-and-Project Calculi (`boxLift`, `LS`, `LS_+`)

Core definitions (`LS.Variant`, `LS.Rule`, `LS.rules`, `LS.IsProof`, `LS.DerivableInSize`,
`LS.RefutableInSize`, `LS.InRound`), Boolean and fractional `[0, 1]^V` soundness, and exact
equivalence between line proofs and the lift-and-project round hierarchy [LovaszSchrijver1991].
-/

public section

open MvPolynomial

namespace Cslib.Logic.PL.LS

/-- Variants of the lift-and-project proof system:
* `boxLift`: fractional box-lift subsystem without Boolean diagonal equations `xᵥ² - xᵥ = 0` or
  PSD squares (sound over `[0, 1]^n`; strictly weaker than `LS_0` in [LovaszSchrijver1991]),
* `ls`: Lovász–Schrijver `LS` with `±(xᵥ² - xᵥ)` diagonal axioms,
* `lsPlus`: Lovász–Schrijver `LS_+`, additionally with nonnegative weighted squares `c · s²` of
  degree-`≤ 1` polynomials. -/
inductive Variant : Type
  | boxLift
  | ls
  | lsPlus
  deriving DecidableEq

/-- Whether Boolean diagonal equations `±(xᵥ² - xᵥ)` are available. -/
@[expose] def Variant.hasBool : Variant → Bool
  | .boxLift => false
  | .ls => true
  | .lsPlus => true

/-- Whether degree-`≤ 2` sum-of-squares axioms `c · s²` (`deg s ≤ 1`) are available. -/
@[expose] def Variant.hasSq : Variant → Bool
  | .boxLift => false
  | .ls => false
  | .lsPlus => true

/-- Strength order `k₁ ≤ k₂` (`boxLift ≤ ls ≤ lsPlus`) on lift-and-project variants. -/
@[expose] def Variant.Le (k₁ k₂ : Variant) : Prop :=
  (k₁.hasBool = true → k₂.hasBool = true) ∧ (k₁.hasSq = true → k₂.hasSq = true)

/-- `boxLift` is the weakest lift-and-project variant. -/
theorem Variant.boxLift_le (k : Variant) : Variant.Le .boxLift k :=
  ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- `lsPlus` is the strongest lift-and-project variant. -/
theorem Variant.le_lsPlus (k : Variant) : Variant.Le k .lsPlus :=
  ⟨fun _ => rfl, fun _ => rfl⟩

section ProofSystem

variable (k : Variant) {V R : Type*} [CommRing R] [LinearOrder R]

/-- Constructors for `LS.rules`. -/
inductive Rule (k : Variant) (V R : Type*) [CommRing R] [LinearOrder R] :
    LineRule (MvPolynomial V R) → Prop where
  | nonneg (v : V) : Rule k V R ⟨[], X v⟩
  | leOne (v : V) : Rule k V R ⟨[], 1 - X v⟩
  | const {c : R} (hc : 0 ≤ c) : Rule k V R ⟨[], C c⟩
  | boolPos (hk : k.hasBool = true) (v : V) : Rule k V R ⟨[], X v ^ 2 - X v⟩
  | boolNeg (hk : k.hasBool = true) (v : V) : Rule k V R ⟨[], X v - X v ^ 2⟩
  | sq (hk : k.hasSq = true) {c : R} (s : MvPolynomial V R) (hc : 0 ≤ c)
      (hs : s.totalDegree ≤ 1) : Rule k V R ⟨[], C c * s ^ 2⟩
  | add (p q : MvPolynomial V R) : Rule k V R ⟨[p, q], p + q⟩
  | smul {c : R} (hc : 0 ≤ c) (p : MvPolynomial V R) : Rule k V R ⟨[p], C c * p⟩
  | mulX (v : V) {p : MvPolynomial V R} (hp : p.totalDegree ≤ 1) : Rule k V R ⟨[p], X v * p⟩
  | mulOneSubX (v : V) {p : MvPolynomial V R} (hp : p.totalDegree ≤ 1) :
      Rule k V R ⟨[p], (1 - X v) * p⟩

/-- The **inference rules of the lift-and-project calculi (`boxLift`, `LS`, `LS_+`)**:
box constraints `xᵥ ≥ 0` and `1 - xᵥ ≥ 0`, nonnegative scalars `C c`, optional diagonal Boolean
equations `±(xᵥ² - xᵥ)`, optional linear squares `c · s²`, positive combinations, and
lift-multiplication of linear (`totalDegree ≤ 1`) lines by `xᵥ` or `1 - xᵥ`. -/
@[expose] def rules (V R : Type*) [CommRing R] [LinearOrder R] :
    Set (LineRule (MvPolynomial V R)) :=
  {r | Rule k V R r}

/-- A **Lovász–Schrijver proof** in variant `k` from inequality hypotheses `Γ`, listed from its
last line to its first. -/
@[expose] def IsProof (Γ : Set (MvPolynomial V R)) (ls : List (MvPolynomial V R)) : Prop :=
  LineProof (rules k V R) Γ ls

/-- Derivability of `p` in variant `k` from `Γ` in at most `s` lines. -/
@[expose] def DerivableInSize (Γ : Set (MvPolynomial V R)) (p : MvPolynomial V R)
    (s : ℕ) : Prop :=
  ∃ ls, IsProof k Γ ls ∧ p ∈ ls ∧ ls.length ≤ s

/-- Refutability (`-1 ≥ 0`) in variant `k` from `Γ` in at most `s` lines. -/
@[expose] def RefutableInSize (Γ : Set (MvPolynomial V R)) (s : ℕ) : Prop :=
  DerivableInSize k Γ (-1) s

end ProofSystem

section Properties

variable {k k' : Variant} {V R : Type*} [CommRing R] [LinearOrder R]
  {Γ : Set (MvPolynomial V R)} {ls : List (MvPolynomial V R)}

private theorem rules_subset_of_le (hle : Variant.Le k k') :
    rules k V R ⊆ rules k' V R := fun _ hr => by
  cases hr with
  | boolPos hk v => exact .boolPos (hle.1 hk) v
  | boolNeg hk v => exact .boolNeg (hle.1 hk) v
  | sq hk s hc hs => exact .sq (hle.2 hk) s hc hs
  | nonneg v => exact .nonneg v
  | leOne v => exact .leOne v
  | const hc => exact .const hc
  | add p q => exact .add p q
  | smul hc p => exact .smul hc p
  | mulX v hp => exact .mulX v hp
  | mulOneSubX v hp => exact .mulOneSubX v hp

/-- Monotonicity of `LS.IsProof` along the variant order `boxLift ≤ ls ≤ lsPlus`. -/
theorem IsProof.mono_variant (hle : Variant.Le k k') (h : IsProof k Γ ls) :
    IsProof k' Γ ls :=
  LineProof.mono_rules h (rules_subset_of_le hle)

/-- Monotonicity of `LS.RefutableInSize` along the variant order `boxLift ≤ ls ≤ lsPlus`. -/
theorem RefutableInSize.mono_variant (hle : Variant.Le k k') {s : ℕ}
    (h : RefutableInSize k Γ s) : RefutableInSize k' Γ s :=
  let ⟨ls, hp, hm, hlen⟩ := h
  ⟨ls, hp.mono_variant hle, hm, hlen⟩

private theorem IsProof.eval_nonneg_aux [IsStrictOrderedRing R] (h : IsProof k Γ ls)
    {x : V → R} (h0 : ∀ v, 0 ≤ x v) (h1 : ∀ v, x v ≤ 1)
    (hbool : k.hasBool = true → ∀ v, x v ^ 2 = x v)
    (hΓ : ∀ f ∈ Γ, 0 ≤ eval x f) : ∀ p ∈ ls, 0 ≤ eval x p := by
  refine LineProof.holds h hΓ fun r hr hp => ?_
  cases hr with
  | nonneg v => simpa using h0 v
  | leOne v => simpa [sub_nonneg] using h1 v
  | const hc => simpa using hc
  | boolPos hk v | boolNeg hk v => simp [hbool hk v]
  | sq _ s hc _ => simpa using mul_nonneg hc (sq_nonneg (eval x s))
  | add p q => simpa using add_nonneg (hp p (by simp)) (hp q (by simp))
  | smul hc p => simpa using mul_nonneg hc (hp p (by simp))
  | mulX v _ => simpa using mul_nonneg (h0 v) (hp _ (by simp))
  | mulOneSubX v _ => simpa using mul_nonneg (sub_nonneg.2 (h1 v)) (hp _ (by simp))

/-- Every `boxLift` line proof preserves fractional box satisfaction `0 ≤ xᵥ ≤ 1`. -/
theorem IsProof.eval_nonneg_of_box [IsStrictOrderedRing R] (h : IsProof .boxLift Γ ls)
    {x : V → R} (h0 : ∀ v, 0 ≤ x v) (h1 : ∀ v, x v ≤ 1)
    (hΓ : ∀ f ∈ Γ, 0 ≤ eval x f) : ∀ p ∈ ls, 0 ≤ eval x p :=
  h.eval_nonneg_aux h0 h1 (fun hk => by cases hk) hΓ

/-- **Boolean soundness of `boxLift`, `LS`, `LS_+`**: over a strictly ordered commutative ring,
every derived line evaluates to `≥ 0` at every `0/1` assignment satisfying `Γ`. -/
theorem IsProof.eval_nonneg_of_bool [IsStrictOrderedRing R] (h : IsProof k Γ ls)
    {σ : V → Bool} (hΓ : ∀ f ∈ Γ, 0 ≤ eval (fun v => ((σ v).toInt : R)) f) :
    ∀ p ∈ ls, 0 ≤ eval (fun v => ((σ v).toInt : R)) p :=
  h.eval_nonneg_aux
    (fun v => by cases σ v <;> simp [Bool.toInt])
    (fun v => by cases σ v <;> simp [Bool.toInt])
    (fun _ v => by cases σ v <;> simp [Bool.toInt])
    hΓ

/-- Refutable systems have no `0/1` solution. -/
theorem RefutableInSize.not_exists_eval_bool [IsStrictOrderedRing R] {s : ℕ}
    (h : RefutableInSize k Γ s) :
    ¬ ∃ σ : V → Bool, ∀ f ∈ Γ, 0 ≤ eval (fun v => ((σ v).toInt : R)) f := by
  rintro ⟨σ, hσ⟩
  obtain ⟨ls, hp, hneg, -⟩ := h
  linarith [zero_lt_one (α := R), show (0 : R) ≤ -1 by simpa using hp.eval_nonneg_of_bool hσ _ hneg]

/-- **CNF soundness of `boxLift`, `LS`, and `LS_+`**: a CNF formula refutable in `boxLift`, `LS`,
or `LS_+` is unsatisfiable. -/
theorem RefutableInSize.not_satisfiable [DecidableEq V] [IsStrictOrderedRing R]
    {φ : CNF V} {s : ℕ}
    (h : RefutableInSize k (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial V R)) s) :
    ¬ φ.Satisfiable := by
  intro ⟨σ, hσ⟩
  refine h.not_exists_eval_bool ⟨σ, SOS.Psatz.forall_mem_cnfIneqs_iff.2 ⟨fun c hc => ?_,
    fun v => by cases hv : σ v <;> simp [hv, Bool.toInt],
    fun v => by cases hv : σ v <;> simp [hv, Bool.toInt]⟩⟩
  rw [← Ineq.holds_iff_eval_toPoly_nonneg]
  exact (CNF.holds_toIneqs_iff σ φ).2 hσ _ (CNF.toIneq_mem_toIneqs hc)

end Properties

/-! ## Lovász–Schrijver Lift-and-Project Round Hierarchy (`InRound`) -/

/-- The `r`-th Lovász–Schrijver lift-and-project closure `InRound k Γ r p`:
* Round `0` contains `Γ`, box constraints `X v`, `1 - X v`, nonnegative scalars `C c`, optional
  `±(X v ^ 2 - X v)` (if `k.hasBool`), and optional linear squares `C c * s ^ 2` (if `k.hasSq`).
* Every round is closed under `+` and `C c * _` (`0 ≤ c`).
* Round `r → r + 1` includes `lift` and lifting any round-`r` **linear** (`totalDegree ≤ 1`)
  inequality `p` by `X v` or `1 - X v`. -/
inductive InRound (k : Variant) {V R : Type*} [CommRing R] [LinearOrder R]
    (Γ : Set (MvPolynomial V R)) : ℕ → MvPolynomial V R → Prop where
  | hyp {p : MvPolynomial V R} (hp : p ∈ Γ) : InRound k Γ 0 p
  | nonneg (v : V) : InRound k Γ 0 (X v)
  | leOne (v : V) : InRound k Γ 0 (1 - X v)
  | const {c : R} (hc : 0 ≤ c) : InRound k Γ 0 (C c)
  | boolPos (hk : k.hasBool = true) (v : V) : InRound k Γ 0 (X v ^ 2 - X v)
  | boolNeg (hk : k.hasBool = true) (v : V) : InRound k Γ 0 (X v - X v ^ 2)
  | sq (hk : k.hasSq = true) {c : R} (s : MvPolynomial V R) (hc : 0 ≤ c)
      (hs : s.totalDegree ≤ 1) : InRound k Γ 0 (C c * s ^ 2)
  | lift {r : ℕ} {p : MvPolynomial V R} (h : InRound k Γ r p) : InRound k Γ (r + 1) p
  | add {r : ℕ} {p q : MvPolynomial V R} (hp : InRound k Γ r p) (hq : InRound k Γ r q) :
      InRound k Γ r (p + q)
  | smul {r : ℕ} {c : R} (hc : 0 ≤ c) {p : MvPolynomial V R} (hp : InRound k Γ r p) :
      InRound k Γ r (C c * p)
  | mulX {r : ℕ} (v : V) {p : MvPolynomial V R} (hp : p.totalDegree ≤ 1)
      (h : InRound k Γ r p) : InRound k Γ (r + 1) (X v * p)
  | mulOneSubX {r : ℕ} (v : V) {p : MvPolynomial V R} (hp : p.totalDegree ≤ 1)
      (h : InRound k Γ r p) : InRound k Γ (r + 1) ((1 - X v) * p)

section InRound

variable {k k' : Variant} {V R : Type*} [CommRing R] [LinearOrder R]
  {Γ : Set (MvPolynomial V R)}

/-- Monotonicity of `InRound` in the round index `r₁ ≤ r₂`. -/
theorem InRound.mono_round {r₁ r₂ : ℕ} {p : MvPolynomial V R}
    (hle : r₁ ≤ r₂) (h : InRound k Γ r₁ p) : InRound k Γ r₂ p := by
  induction hle with
  | refl => exact h
  | step _ ih => exact .lift ih

/-- Monotonicity of `InRound` along the variant order `boxLift ≤ ls ≤ lsPlus`. -/
theorem InRound.mono_variant (hle : Variant.Le k k') {r : ℕ} {p : MvPolynomial V R}
    (h : InRound k Γ r p) : InRound k' Γ r p := by
  induction h with
  | hyp hp => exact .hyp hp
  | nonneg v => exact .nonneg v
  | leOne v => exact .leOne v
  | const hc => exact .const hc
  | boolPos hk v => exact .boolPos (hle.1 hk) v
  | boolNeg hk v => exact .boolNeg (hle.1 hk) v
  | sq hk s hc hs => exact .sq (hle.2 hk) s hc hs
  | lift _ ih => exact .lift ih
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | smul hc _ ih => exact .smul hc ih
  | mulX v hp _ ih => exact .mulX v hp ih
  | mulOneSubX v hp _ ih => exact .mulOneSubX v hp ih

private theorem exists_isProof_of_axiom {p : MvPolynomial V R}
    (hr : Rule k V R ⟨[], p⟩) : ∃ ls, IsProof k Γ ls ∧ p ∈ ls :=
  ⟨[p], LineProof.step (R := rules k V R) .nil hr (by simp), List.mem_cons_self⟩

private theorem exists_isProof_of_unary {p q : MvPolynomial V R}
    (hr : Rule k V R ⟨[p], q⟩) (hp : ∃ ls, IsProof k Γ ls ∧ p ∈ ls) :
    ∃ ls, IsProof k Γ ls ∧ q ∈ ls :=
  let ⟨ls, hls, hm⟩ := hp
  ⟨q :: ls, LineProof.step (R := rules k V R) hls hr (by simp [hm]), List.mem_cons_self⟩

/-- Every `InRound` derivation converts into a finite `LS.IsProof` line derivation. -/
theorem InRound.exists_isProof {r : ℕ} {p : MvPolynomial V R} (h : InRound k Γ r p) :
    ∃ ls, IsProof k Γ ls ∧ p ∈ ls := by
  induction h with
  | hyp hp => exact ⟨[_], LineProof.nil.hyp hp, List.mem_cons_self⟩
  | nonneg v => exact exists_isProof_of_axiom (.nonneg v)
  | leOne v => exact exists_isProof_of_axiom (.leOne v)
  | const hc => exact exists_isProof_of_axiom (.const hc)
  | boolPos hk v => exact exists_isProof_of_axiom (.boolPos hk v)
  | boolNeg hk v => exact exists_isProof_of_axiom (.boolNeg hk v)
  | sq hk s hc hs => exact exists_isProof_of_axiom (.sq hk s hc hs)
  | lift _ ih => exact ih
  | add _ _ ih1 ih2 =>
    obtain ⟨ls₁, h₁, hm₁⟩ := ih1
    obtain ⟨ls₂, h₂, hm₂⟩ := ih2
    exact ⟨(_ + _) :: (ls₁ ++ ls₂),
      LineProof.step (h₁.append h₂) (Rule.add _ _) (by simp [hm₁, hm₂]), List.mem_cons_self⟩
  | smul hc _ ih => exact exists_isProof_of_unary (.smul hc _) ih
  | mulX v hp _ ih => exact exists_isProof_of_unary (.mulX v hp) ih
  | mulOneSubX v hp _ ih => exact exists_isProof_of_unary (.mulOneSubX v hp) ih

/-- Every line of a `LS.IsProof` derivation lies in `InRound k Γ ls.length`. -/
theorem IsProof.inRound {ls : List (MvPolynomial V R)} (h : IsProof k Γ ls) :
    ∀ p ∈ ls, InRound k Γ ls.length p := by
  induction h with
  | nil => exact fun _ hp => nomatch hp
  | hyp _ hx ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hm
    · exact (InRound.hyp hx).mono_round (Nat.zero_le _)
    · exact (ih p hm).lift
  | @step ls r _ hr hprem ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hm
    · have h0 : ∀ {q}, InRound k Γ 0 q → InRound k Γ (ls.length + 1) q :=
        fun hq => hq.mono_round (Nat.zero_le _)
      cases hr with
      | nonneg v => exact h0 (.nonneg v)
      | leOne v => exact h0 (.leOne v)
      | const hc => exact h0 (.const hc)
      | boolPos hk v => exact h0 (.boolPos hk v)
      | boolNeg hk v => exact h0 (.boolNeg hk v)
      | sq hk s hc hs => exact h0 (.sq hk s hc hs)
      | add a b => exact ((ih a (hprem a (by simp))).add (ih b (hprem b (by simp)))).lift
      | smul hc a => exact ((ih a (hprem a (by simp))).smul hc).lift
      | mulX v hd => exact (ih _ (hprem _ (by simp))).mulX v hd
      | mulOneSubX v hd => exact (ih _ (hprem _ (by simp))).mulOneSubX v hd
    · exact (ih p hm).lift

/-- Soundness of `InRound` on `0/1` solutions. -/
theorem InRound.eval_nonneg_of_bool [IsStrictOrderedRing R] {r : ℕ} {p : MvPolynomial V R}
    (h : InRound k Γ r p) {σ : V → Bool}
    (hΓ : ∀ f ∈ Γ, 0 ≤ eval (fun v => ((σ v).toInt : R)) f) :
    0 ≤ eval (fun v => ((σ v).toInt : R)) p :=
  let ⟨_, hls, hm⟩ := h.exists_isProof
  hls.eval_nonneg_of_bool hΓ _ hm

/-- Fractional `[0, 1]` box soundness of the `boxLift` round hierarchy. -/
theorem InRound.eval_nonneg_of_box [IsStrictOrderedRing R] {r : ℕ} {p : MvPolynomial V R}
    (h : InRound .boxLift Γ r p) {x : V → R} (h0 : ∀ v, 0 ≤ x v) (h1 : ∀ v, x v ≤ 1)
    (hΓ : ∀ f ∈ Γ, 0 ≤ eval x f) : 0 ≤ eval x p :=
  let ⟨_, hls, hm⟩ := h.exists_isProof
  hls.eval_nonneg_of_box h0 h1 hΓ _ hm

end InRound

end Cslib.Logic.PL.LS
