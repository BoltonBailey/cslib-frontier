/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.Resolution.Pigeonhole
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Polynomial-size Extended Frege refutations of the pigeonhole principle

This module formalizes **Cook's polynomial-size Extended Frege (`EF`) refutations of the
pigeonhole principle `PHP^{n+1}_n`** ([Cook and Reckhow][CookReckhow1979]; [Jukna][Jukna2012]) and
derives the resulting **unconditional exponential proof-complexity separation of Extended Frege
over Resolution** combined with Haken's exponential resolution lower bound ([Haken][Haken1985];
`Cslib.Logic.PL.CNF.two_pow_le_of_refutableInSize_pigeonhole`).

To supply fresh extension atoms for `Cslib.Logic.PL.EF.IsProof`, `CNF.pigeonhole (n + 1) n` is
embedded via `Sum.inl` into `(Fin (n + 1) × Fin n) ⊕ ℕ`. Starting from level `m = n` (the original
pigeonhole variables `Sum.inl (i, j)`), Cook's construction descends from `m + 1` to `m`
(`1 ≤ m < n`) by introducing fresh extension atoms
`p^m_{i, j} := Sum.inr (Nat.pair m (Nat.pair i j))` with Cook's extension axioms

```
p^m_{i, j} ↔ p^{m+1}_{i, j} ∨ (p^{m+1}_{i, m} ∧ p^{m+1}_{m+1, j})
```

and deriving every level-`m` hole clause in constant symbol size and every level-`m` pigeon clause
in `O(m²)` symbol size (using direct sized Hilbert combinators, avoiding any deduction-theorem
blowup), reaching `PHP²_1` at level `m = 1` and deriving `⊥`. Across all `n` levels, the entire
Extended Frege refutation has **total AST symbol size `O((n + 1)⁴)`** (`cookSizeBound n`, measured
by `Cslib.Logic.PL.Frege.proofSize`, counting each atom as one node).

Because resolution refutation size is preserved under injective relabelling
(`Cslib.Logic.PL.CNF.RefutableInSize.of_relabel`), the exact same relabelled CNF family
`((CNF.pigeonhole (n + 1) n).relabel Sum.inl)` admits `O((n + 1)⁴)` **AST symbol-size** Extended
Frege refutations while every resolution refutation requires at least `2 ^ (n / 24)` **lines**
(`Cslib.Logic.PL.EF.two_pow_le_of_forall_refutableInSize_pigeonhole`,
`Cslib.Logic.PL.EF.not_exists_polynomiallyBounded_resolution_simulates_pigeonhole`).

## Main definitions

* `Cslib.Logic.PL.EF.cookSizeBound`: explicit quartic `O((n + 1)⁴)` AST symbol-size upper bound for
  Cook's `EF` refutation of `PHP^{n+1}_n`.

## Main results

* `Cslib.Logic.PL.EF.refutableInSize_pigeonhole_succ`: **Cook's theorem**: for every `n`,
  `((CNF.pigeonhole (n + 1) n).relabel Sum.inl).map Clause.toFormula` has an Extended Frege
  refutation of total AST symbol size at most `cookSizeBound n`.
* `Cslib.Logic.PL.EF.exists_polynomiallyBounded_refutableInSize_pigeonhole`: there is a
  `Cslib.PolynomiallyBounded` symbol-size bound for Extended Frege refutations of `PHP^{n+1}_n`.
* `Cslib.Logic.PL.EF.two_pow_le_of_forall_refutableInSize_pigeonhole`: quantitative exponential
  separation `2 ^ (n / 24) ≤ f (cookSizeBound n)` between Extended Frege AST symbol size and
  resolution line count on `PHP^{n+1}_n`.
* `Cslib.Logic.PL.EF.not_exists_polynomiallyBounded_resolution_simulates_pigeonhole`: resolution
  does not polynomially simulate Extended Frege, even when `EF` is charged total AST symbol size
  and resolution is charged only line count.

## References

* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
* [A. Haken, *The intractability of resolution*][Haken1985]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Logic.PL.EF

open Frege Frege.Formula CNF

/-! ### Sized Frege combinators preserving an atom predicate -/

section SizedCombinators

variable {V : Type*}

/-- Every atom occurring in `φ` satisfies `P`. -/
private def ValidVars (P : V → Prop) (φ : Formula V) : Prop :=
  ∀ v ∈ φ.atoms, P v

private theorem validVars_bot (P : V → Prop) : ValidVars P (⊥ : Formula V) := by
  intro v hv
  simp [Proposition.atoms] at hv

private theorem validVars_of_atoms_append {P : V → Prop} {φ ψ χ : Formula V}
    (h : χ.atoms = φ.atoms ++ ψ.atoms) : ValidVars P χ ↔ ValidVars P φ ∧ ValidVars P ψ := by
  simp only [ValidVars, h, List.mem_append]
  exact ⟨fun h => ⟨fun v hv => h v (.inl hv), fun v hv => h v (.inr hv)⟩,
    fun ⟨h₁, h₂⟩ v hv => hv.elim (h₁ v) (h₂ v)⟩

private theorem validVars_imp {P : V → Prop} {φ ψ : Formula V} :
    ValidVars P (imp φ ψ) ↔ ValidVars P φ ∧ ValidVars P ψ :=
  validVars_of_atoms_append rfl

private theorem validVars_and {P : V → Prop} {φ ψ : Formula V} :
    ValidVars P (.and φ ψ) ↔ ValidVars P φ ∧ ValidVars P ψ :=
  validVars_of_atoms_append rfl

private theorem validVars_or {P : V → Prop} {φ ψ : Formula V} :
    ValidVars P (.or φ ψ) ↔ ValidVars P φ ∧ ValidVars P ψ :=
  validVars_of_atoms_append rfl

private theorem validVars_var {P : V → Prop} {v : V} (hv : P v) : ValidVars P (var v) := fun _ hu =>
  (List.mem_singleton.1 hu) ▸ hv

private theorem validVars_neg {P : V → Prop} {φ : Formula V} :
    ValidVars P (Proposition.neg φ) ↔ ValidVars P φ := by
  simp only [ValidVars, Proposition.atoms, List.append_nil]

private theorem validVars_iff {P : V → Prop} {φ ψ : Formula V} :
    ValidVars P (Formula.iff φ ψ) ↔ ValidVars P φ ∧ ValidVars P ψ := by
  simp only [Formula.iff, validVars_and, validVars_imp]
  tauto

private theorem validVars_imps {P : V → Prop} {Δ : List (Formula V)} {R : Formula V}
    (hΔ : ∀ δ ∈ Δ, ValidVars P δ) (hR : ValidVars P R) : ValidVars P (imps Δ R) := by
  induction Δ with
  | nil => exact hR
  | cons a Δ ih =>
    rw [imps_cons, validVars_imp]
    exact ⟨hΔ a List.mem_cons_self, ih fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)⟩

private theorem imps_append (as bs : List (Formula V)) (R : Formula V) :
    imps (as ++ bs) R = imps as (imps bs R) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [imps_cons, ih]

private theorem size_imp (φ ψ : Formula V) : (imp φ ψ).size = φ.size + ψ.size + 1 := rfl

private theorem size_imps_le {Δ : List (Formula V)} {R : Formula V} {B : ℕ}
    (hΔ : ∀ δ ∈ Δ, δ.size ≤ B) : (imps Δ R).size ≤ Δ.length * (B + 1) + R.size := by
  have h := proofSize_le_mul hΔ
  rw [Formula.size_imps, Nat.mul_add_one]
  omega

/-- A Frege derivation of `φ` from `Γ` of total symbol size at most `s` using only atoms satisfying
`P`. -/
private def DerivesInOn (P : V → Prop) (Γ : List (Formula V)) (φ : Formula V) (s : ℕ) : Prop :=
  ∃ M, Frege.IsProof Γ M ∧ φ ∈ M ∧ proofSize M ≤ s ∧ ∀ χ ∈ M, ValidVars P χ

private theorem DerivesInOn.valid {P : V → Prop} {Γ : List (Formula V)} {φ : Formula V} {s : ℕ}
    (h : DerivesInOn P Γ φ s) : ValidVars P φ :=
  let ⟨_, _, hφ, _, hv⟩ := h
  hv φ hφ

private theorem DerivesInOn.mono {P : V → Prop} {Γ : List (Formula V)} {φ : Formula V} {s t : ℕ}
    (h : DerivesInOn P Γ φ s) (hst : s ≤ t) : DerivesInOn P Γ φ t :=
  let ⟨M, hM, hφ, hs, hv⟩ := h
  ⟨M, hM, hφ, hs.trans hst, hv⟩

private theorem dAx {P : V → Prop} {Γ : List (Formula V)} {φ : Formula V} (h : Frege.IsAxiom φ)
    (hv : ValidVars P φ) : DerivesInOn P Γ φ φ.size :=
  ⟨[φ], Frege.IsProof.nil.ax h, List.mem_cons_self, by simp,
    fun _ hχ => (List.mem_singleton.1 hχ) ▸ hv⟩

private theorem dHyp {P : V → Prop} {Γ : List (Formula V)} {φ : Formula V} (h : φ ∈ Γ)
    (hv : ValidVars P φ) : DerivesInOn P Γ φ φ.size :=
  ⟨[φ], Frege.IsProof.nil.hyp h, List.mem_cons_self, by simp,
    fun _ hχ => (List.mem_singleton.1 hχ) ▸ hv⟩

private theorem DerivesInOn.dMp {P : V → Prop} {Γ : List (Formula V)} {φ ψ : Formula V} {s₁ s₂ : ℕ}
    (h₁ : DerivesInOn P Γ (imp φ ψ) s₁) (h₂ : DerivesInOn P Γ φ s₂) :
    DerivesInOn P Γ ψ (ψ.size + s₁ + s₂) := by
  obtain ⟨M₁, hM₁, h1, hs₁, hv₁⟩ := h₁
  obtain ⟨M₂, hM₂, h2, hs₂, hv₂⟩ := h₂
  refine ⟨ψ :: (M₂ ++ M₁), (hM₁.append hM₂).mp (List.mem_append_left _ h2)
    (List.mem_append_right _ h1), List.mem_cons_self, ?_, ?_⟩
  · simp only [proofSize_cons, proofSize_append]
    omega
  · intro χ hχ
    rcases List.mem_cons.1 hχ with rfl | hχ
    · exact (validVars_imp.1 (hv₁ _ h1)).2
    · rcases List.mem_append.1 hχ with hχ | hχ
      · exact hv₂ χ hχ
      · exact hv₁ χ hχ

private theorem dId {P : V → Prop} {Γ : List (Formula V)} (φ : Formula V) (hφ : ValidVars P φ) :
    DerivesInOn P Γ (imp φ φ) (25 * φ.size + 20) := by
  have h1 := dAx (P := P) (Γ := Γ) (.s φ (imp φ φ) φ) (by simp [validVars_imp, hφ])
  have h2 := dAx (P := P) (Γ := Γ) (.k φ (imp φ φ)) (by simp [validVars_imp, hφ])
  have h3 := dAx (P := P) (Γ := Γ) (.k φ φ) (by simp [validVars_imp, hφ])
  refine ((h1.dMp h2).dMp h3).mono ?_
  simp only [size_imp]
  omega

private theorem dLift {P : V → Prop} {Γ : List (Formula V)} (a : Formula V) (ha : ValidVars P a)
    {φ : Formula V} {s : ℕ} (h : DerivesInOn P Γ φ s) :
    DerivesInOn P Γ (imp a φ) (s + 3 * φ.size + 2 * a.size + 4) := by
  have hφ := h.valid
  refine ((dAx (P := P) (Γ := Γ) (.k φ a) (by simp [validVars_imp, hφ, ha])).dMp h).mono ?_
  simp only [size_imp]
  omega

private theorem dTrans {P : V → Prop} {Γ : List (Formula V)} {A B C : Formula V} {s₁ s₂ : ℕ}
    (h₁ : DerivesInOn P Γ (imp A B) s₁) (h₂ : DerivesInOn P Γ (imp B C) s₂) :
    DerivesInOn P Γ (imp A C) (s₁ + s₂ + 15 * (A.size + B.size + C.size) + 25) := by
  have hA := (validVars_imp.1 h₁.valid).1
  have hB := (validVars_imp.1 h₁.valid).2
  have hC := (validVars_imp.1 h₂.valid).2
  have hs := dAx (P := P) (Γ := Γ) (.s A B C) (by simp [validVars_imp, hA, hB, hC])
  refine ((hs.dMp (dLift A hA h₂)).dMp h₁).mono ?_
  simp only [size_imp]
  omega

private theorem dFlip {P : V → Prop} {Γ : List (Formula V)} {A B C : Formula V} {s : ℕ}
    (h : DerivesInOn P Γ (imp A (imp B C)) s) :
    DerivesInOn P Γ (imp B (imp A C)) (s + 50 * (A.size + B.size + C.size) + 80) := by
  have hA := (validVars_imp.1 h.valid).1
  have hBC := validVars_imp.1 (validVars_imp.1 h.valid).2
  have hs := dAx (P := P) (Γ := Γ) (.s A B C) (by simp [validVars_imp, hA, hBC.1, hBC.2])
  have hk := dAx (P := P) (Γ := Γ) (.k B A) (by simp [validVars_imp, hA, hBC.1])
  refine (dTrans hk (hs.dMp h)).mono ?_
  simp only [size_imp]
  omega

private theorem dCompR {P : V → Prop} {Γ : List (Formula V)} (A : Formula V) (hA : ValidVars P A)
    {B C : Formula V} {s : ℕ} (h : DerivesInOn P Γ (imp B C) s) :
    DerivesInOn P Γ (imp (imp A B) (imp A C)) (s + 15 * (A.size + B.size + C.size) + 25) := by
  have hB := (validVars_imp.1 h.valid).1
  have hC := (validVars_imp.1 h.valid).2
  have hs := dAx (P := P) (Γ := Γ) (.s A B C) (by simp [validVars_imp, hA, hB, hC])
  refine (hs.dMp (dLift A hA h)).mono ?_
  simp only [size_imp]
  omega

private theorem dCompRScheme {P : V → Prop} {Γ : List (Formula V)} (A B C : Formula V)
    (hA : ValidVars P A) (hB : ValidVars P B) (hC : ValidVars P C) :
    DerivesInOn P Γ (imp (imp B C) (imp (imp A B) (imp A C)))
      (100 * (A.size + B.size + C.size) + 150) := by
  have hk := dAx (P := P) (Γ := Γ) (.k (imp B C) A) (by simp [validVars_imp, hA, hB, hC])
  have hs := dAx (P := P) (Γ := Γ) (.s A B C) (by simp [validVars_imp, hA, hB, hC])
  refine (dTrans hk hs).mono ?_
  simp only [size_imp]
  omega

private theorem dCompLScheme {P : V → Prop} {Γ : List (Formula V)} (A B C : Formula V)
    (hA : ValidVars P A) (hB : ValidVars P B) (hC : ValidVars P C) :
    DerivesInOn P Γ (imp (imp A B) (imp (imp B C) (imp A C)))
      (300 * (A.size + B.size + C.size) + 450) := by
  refine (dFlip (dCompRScheme A B C hA hB hC)).mono ?_
  simp only [size_imp]
  omega

private theorem dCompL {P : V → Prop} {Γ : List (Formula V)} (C : Formula V) (hC : ValidVars P C)
    {A B : Formula V} {s : ℕ} (h : DerivesInOn P Γ (imp A B) s) :
    DerivesInOn P Γ (imp (imp B C) (imp A C)) (s + 310 * (A.size + B.size + C.size) + 470) := by
  have hA := (validVars_imp.1 h.valid).1
  have hB := (validVars_imp.1 h.valid).2
  refine ((dCompLScheme A B C hA hB hC).dMp h).mono ?_
  simp only [size_imp]
  omega

private theorem dFlipScheme {P : V → Prop} {Γ : List (Formula V)} (A B C : Formula V)
    (hA : ValidVars P A) (hB : ValidVars P B) (hC : ValidVars P C) :
    DerivesInOn P Γ (imp (imp A (imp B C)) (imp B (imp A C)))
      (1000 * (A.size + B.size + C.size) + 1500) := by
  have hs := dAx (P := P) (Γ := Γ) (.s A B C) (by simp [validVars_imp, hA, hB, hC])
  have hk := dAx (P := P) (Γ := Γ) (.k B A) (by simp [validVars_imp, hA, hB])
  have hc := dCompL (imp A C) (by simp [validVars_imp, hA, hC]) hk
  refine (dTrans hs hc).mono ?_
  simp only [size_imp]
  omega

private theorem dImpContramap {P : V → Prop} {Γ : List (Formula V)} {A B Q R : Formula V}
    {s₁ s₂ : ℕ} (h₁ : DerivesInOn P Γ (imp A B) s₁) (h₂ : DerivesInOn P Γ (imp Q R) s₂) :
    DerivesInOn P Γ (imp (imp B Q) (imp A R))
      (s₁ + s₂ + 400 * (A.size + B.size + Q.size + R.size) + 600) := by
  have hA := (validVars_imp.1 h₁.valid).1
  have hQ := (validVars_imp.1 h₂.valid).1
  refine (dTrans (dCompL Q hQ h₁) (dCompR A hA h₂)).mono ?_
  simp only [size_imp]
  omega

private theorem dImpContramapUnder {P : V → Prop} {Γ : List (Formula V)} {q A B Q R : Formula V}
    {s₁ s₂ : ℕ} (h₁ : DerivesInOn P Γ (imp q (imp A B)) s₁)
    (h₂ : DerivesInOn P Γ (imp q (imp Q R)) s₂) :
    DerivesInOn P Γ (imp q (imp (imp B Q) (imp A R)))
      (s₁ + s₂ + 1800 * (q.size + A.size + B.size + Q.size + R.size) + 2600) := by
  have hq := (validVars_imp.1 h₁.valid).1
  have hAB := validVars_imp.1 (validVars_imp.1 h₁.valid).2
  have hQR := validVars_imp.1 (validVars_imp.1 h₂.valid).2
  have f₁ := dTrans h₁ (dCompLScheme A B Q hAB.1 hAB.2 hQR.1)
  have f₂ := dTrans h₂ (dCompRScheme A Q R hAB.1 hQR.1 hQR.2)
  have hX : ValidVars P (imp B Q) := by simp [validVars_imp, hAB.2, hQR.1]
  have hY : ValidVars P (imp A Q) := by simp [validVars_imp, hAB.1, hQR.1]
  have hZ : ValidVars P (imp A R) := by simp [validVars_imp, hAB.1, hQR.2]
  have hcomp := dTrans f₁ (dCompLScheme (imp B Q) (imp A Q) (imp A R) hX hY hZ)
  have hs := dAx (P := P) (Γ := Γ) (.s q (imp (imp A Q) (imp A R)) (imp (imp B Q) (imp A R)))
    (by simp [validVars_imp, hq, hX, hY, hZ])
  refine ((hs.dMp hcomp).dMp f₂).mono ?_
  simp only [size_imp]
  omega

/-- Map the conclusion `R₁ ↦ R₂` under `imps Δ`, with quadratic symbol size. -/
private theorem dImpsMapRight {P : V → Prop} {Γ : List (Formula V)} {R₁ R₂ : Formula V} {s : ℕ}
    (h : DerivesInOn P Γ (imp R₁ R₂) s) {B : ℕ} :
    ∀ (Δ : List (Formula V)), (∀ δ ∈ Δ, ValidVars P δ ∧ δ.size ≤ B) →
      DerivesInOn P Γ (imp (imps Δ R₁) (imps Δ R₂))
        (s + Δ.length * (40 * (Δ.length * (B + 1) + B + R₁.size + R₂.size) + 30))
  | [], _ => by simpa [imps_nil] using h
  | a :: Δ, hΔ => by
    have ha := hΔ a List.mem_cons_self
    have hΔ' : ∀ δ ∈ Δ, ValidVars P δ ∧ δ.size ≤ B := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
    have ih := dImpsMapRight h Δ hΔ'
    have hsz1 : (imps Δ R₁).size ≤ Δ.length * (B + 1) + R₁.size :=
      size_imps_le fun δ hδ => (hΔ' δ hδ).2
    have hsz2 : (imps Δ R₂).size ≤ Δ.length * (B + 1) + R₂.size :=
      size_imps_le fun δ hδ => (hΔ' δ hδ).2
    refine (dCompR a ha.1 ih).mono ?_
    simp only [List.length_cons]
    nlinarith

/-- Contravariantly map antecedents `bs ↦ as` along pointwise implications `aᵢ → bᵢ`. -/
private theorem dImpsMapImp {P : V → Prop} {Γ : List (Formula V)} {R : Formula V}
    (hR : ValidVars P R) {B s₀ : ℕ} :
    ∀ (as bs : List (Formula V)) (hlen : as.length = bs.length),
      (∀ a ∈ as, a.size ≤ B) → (∀ b ∈ bs, b.size ≤ B) →
      (∀ k (hk : k < as.length), DerivesInOn P Γ (imp as[k] (bs[k]'(hlen ▸ hk))) s₀) →
      DerivesInOn P Γ (imp (imps bs R) (imps as R))
        (25 * R.size + 20 +
          as.length * (s₀ + 1200 * (as.length * (B + 1) + B + R.size) + 1000))
  | [], [], _, _, _, _ => by
    simpa using dId (P := P) (Γ := Γ) R hR
  | a :: as, b :: bs, hlen, has, hbs, himp => by
    have hlen' : as.length = bs.length := by simpa using hlen
    have ha := has a List.mem_cons_self
    have hb := hbs b List.mem_cons_self
    have has' : ∀ x ∈ as, x.size ≤ B := fun x hx => has x (List.mem_cons_of_mem _ hx)
    have hbs' : ∀ x ∈ bs, x.size ≤ B := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    have h0 : DerivesInOn P Γ (imp a b) s₀ := himp 0 (by simp)
    have ih := dImpsMapImp hR as bs hlen' has' hbs' fun k hk => himp (k + 1) (by simpa using hk)
    have hszA : (imps as R).size ≤ as.length * (B + 1) + R.size := size_imps_le has'
    have hszB : (imps bs R).size ≤ as.length * (B + 1) + R.size := by
      simpa [hlen'] using size_imps_le (R := R) hbs'
    refine (dImpContramap h0 ih).mono ?_
    simp only [List.length_cons]
    nlinarith
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

/-- Contravariantly map antecedents `cs ↦ as` under a shared assumption `q` along `q → aᵢ → cᵢ`. -/
private theorem dImpsMapImpUnder {P : V → Prop} {Γ : List (Formula V)} {q R : Formula V}
    {B s₀ sR : ℕ} (hR : DerivesInOn P Γ (imp q (imp R ⊥)) sR) :
    ∀ (as cs : List (Formula V)) (hlen : as.length = cs.length),
      (∀ a ∈ as, a.size ≤ B) → (∀ c ∈ cs, c.size ≤ B) →
      (∀ k (hk : k < as.length), DerivesInOn P Γ (imp q (imp as[k] (cs[k]'(hlen ▸ hk)))) s₀) →
      DerivesInOn P Γ (imp q (imp (imps cs R) (imps as ⊥)))
        (sR + as.length *
          (s₀ + 5000 * (q.size + as.length * (B + 1) + B + R.size + 1) + 4000))
  | [], [], _, _, _, _ => by simpa using hR
  | a :: as, c :: cs, hlen, has, hcs, himp => by
    have hlen' : as.length = cs.length := by simpa using hlen
    have ha := has a List.mem_cons_self
    have hc := hcs c List.mem_cons_self
    have has' : ∀ x ∈ as, x.size ≤ B := fun x hx => has x (List.mem_cons_of_mem _ hx)
    have hcs' : ∀ x ∈ cs, x.size ≤ B := fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    have h0 : DerivesInOn P Γ (imp q (imp a c)) s₀ := himp 0 (by simp)
    have ih := dImpsMapImpUnder hR as cs hlen' has' hcs'
      fun k hk => himp (k + 1) (by simpa using hk)
    have hszA : (imps as ⊥).size ≤ as.length * (B + 1) + 1 := size_imps_le has'
    have hszC : (imps cs R).size ≤ as.length * (B + 1) + R.size := by
      simpa [hlen'] using size_imps_le (R := R) hcs'
    refine (dImpContramapUnder h0 ih).mono ?_
    simp only [List.length_cons]
    nlinarith
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

/-- Push a leading antecedent `q` inside `imps Δ R`. -/
private theorem dImpsSwapScheme {P : V → Prop} {Γ : List (Formula V)} (q R : Formula V)
    (hq : ValidVars P q) (hR : ValidVars P R) {B : ℕ} :
    ∀ (Δ : List (Formula V)), (∀ δ ∈ Δ, ValidVars P δ ∧ δ.size ≤ B) →
      DerivesInOn P Γ (imp (imp q (imps Δ R)) (imps Δ (imp q R)))
        (25 * (q.size + R.size + 1) + 20 +
          Δ.length * (2500 * (q.size + Δ.length * (B + 1) + B + R.size + 1) + 2000))
  | [], _ => by
    simpa [imps_nil, size_imp] using
      dId (P := P) (Γ := Γ) (imp q R) (by simp [validVars_imp, hq, hR])
  | a :: Δ, hΔ => by
    have ha := hΔ a List.mem_cons_self
    have hΔ' : ∀ δ ∈ Δ, ValidVars P δ ∧ δ.size ≤ B := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
    have ih := dImpsSwapScheme (Γ := Γ) q R hq hR Δ hΔ'
    have hP : ValidVars P (imps Δ R) := validVars_imps (fun δ hδ => (hΔ' δ hδ).1) hR
    have hflip := dFlipScheme (P := P) (Γ := Γ) q a (imps Δ R) hq ha.1 hP
    have hstep := dTrans hflip (dCompR a ha.1 ih)
    have hszP : (imps Δ R).size ≤ Δ.length * (B + 1) + R.size :=
      size_imps_le fun δ hδ => (hΔ' δ hδ).2
    have hszQ : (imps Δ (imp q R)).size ≤ Δ.length * (B + 1) + (q.size + R.size + 1) :=
      size_imps_le fun δ hδ => (hΔ' δ hδ).2
    refine hstep.mono ?_
    simp only [List.length_cons, size_imp]
    nlinarith

/-- Distribute `imps Δ` over implication, with explicit quadratic symbol size. -/
private theorem dImpsDist {P : V → Prop} {Γ : List (Formula V)} (q R : Formula V)
    (hq : ValidVars P q) (hR : ValidVars P R) {B : ℕ} :
    ∀ (Δ : List (Formula V)), (∀ δ ∈ Δ, ValidVars P δ ∧ δ.size ≤ B) →
      DerivesInOn P Γ (imp (imps Δ (imp q R)) (imp (imps Δ q) (imps Δ R)))
        (25 * (q.size + R.size + 1) + 20 +
          Δ.length * (250 * (q.size + Δ.length * (B + 1) + B + R.size + 1) + 200))
  | [], _ => by
    simpa [imps_nil, size_imp] using
      dId (P := P) (Γ := Γ) (imp q R) (by simp [validVars_imp, hq, hR])
  | a :: Δ, hΔ => by
    have ha := hΔ a List.mem_cons_self
    have hΔ' : ∀ δ ∈ Δ, ValidVars P δ ∧ δ.size ≤ B := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
    have ih := dImpsDist (Γ := Γ) q R hq hR Δ hΔ'
    have h1 : ValidVars P (imps Δ (imp q R)) :=
      validVars_imps (fun δ hδ => (hΔ' δ hδ).1) (by simp [validVars_imp, hq, hR])
    have h2 : ValidVars P (imps Δ q) := validVars_imps (fun δ hδ => (hΔ' δ hδ).1) hq
    have h3 : ValidVars P (imps Δ R) := validVars_imps (fun δ hδ => (hΔ' δ hδ).1) hR
    have hs1 := dAx (P := P) (Γ := Γ) (.s a (imps Δ (imp q R)) (imp (imps Δ q) (imps Δ R)))
      (by simp [validVars_imp, ha.1, h1, h2, h3])
    have hs2 := dAx (P := P) (Γ := Γ) (.s a (imps Δ q) (imps Δ R))
      (by simp [validVars_imp, ha.1, h2, h3])
    have hstep := dTrans (hs1.dMp (dLift a ha.1 ih)) hs2
    have hsz1 : (imps Δ (imp q R)).size ≤ Δ.length * (B + 1) + (q.size + R.size + 1) :=
      size_imps_le fun δ hδ => (hΔ' δ hδ).2
    have hsz2 : (imps Δ q).size ≤ Δ.length * (B + 1) + q.size :=
      size_imps_le fun δ hδ => (hΔ' δ hδ).2
    have hsz3 : (imps Δ R).size ≤ Δ.length * (B + 1) + R.size :=
      size_imps_le fun δ hδ => (hΔ' δ hδ).2
    refine hstep.mono ?_
    simp only [List.length_cons, size_imp]
    nlinarith

/-- Replay a `DerivesInOn P (Γ ++ Δ)` proof on top of an `EF.IsProof Γ φ L` containing `Δ`,
preserving the atom predicate `P` on all lines of the extended proof. -/
private theorem ef_cut_on {P : V → Prop} {Γ Δ L : List (Formula V)} {φ ψ : Formula V} {s : ℕ}
    (hL : EF.IsProof Γ φ L) (hLv : ∀ χ ∈ L, ValidVars P χ) (hΔ : ∀ δ ∈ Δ, δ ∈ L)
    (hψ : DerivesInOn P (Γ ++ Δ) ψ s) :
    ∃ M', EF.IsProof Γ φ (M' ++ L) ∧ proofSize M' ≤ s ∧ ψ ∈ M' ++ L ∧
      ∀ χ ∈ M' ++ L, ValidVars P χ := by
  obtain ⟨M, hM, hψM, hsM, hvM⟩ := hψ
  have hcons {M' M₀ : List (Formula V)} {x : Formula V} (hx : EF.IsProof Γ φ (x :: M' ++ L))
      (hs' : proofSize M' ≤ proofSize M₀) (hmem : ∀ τ ∈ M₀, τ ∈ M' ++ L)
      (hv' : ∀ τ ∈ M', ValidVars P τ) (hvx : ValidVars P x) :
      ∃ N, EF.IsProof Γ φ (N ++ L) ∧ proofSize N ≤ proofSize (x :: M₀) ∧
        (∀ τ ∈ x :: M₀, τ ∈ N ++ L) ∧ ∀ τ ∈ N, ValidVars P τ :=
    ⟨x :: M', hx, by simp only [proofSize_cons]; omega,
      List.forall_mem_cons.2 ⟨List.mem_cons_self, fun τ hτ => List.mem_cons_of_mem _ (hmem τ hτ)⟩,
      List.forall_mem_cons.2 ⟨hvx, hv'⟩⟩
  have hreplay : ∀ (M : List (Formula V)), Frege.IsProof (Γ ++ Δ) M → (∀ χ ∈ M, ValidVars P χ) →
      ∃ M', EF.IsProof Γ φ (M' ++ L) ∧ proofSize M' ≤ proofSize M ∧
        (∀ χ ∈ M, χ ∈ M' ++ L) ∧ ∀ χ ∈ M', ValidVars P χ := by
    intro M hM hvM
    induction hM with
    | nil => exact ⟨[], hL, le_rfl, by simp, by simp⟩
    | @hyp M₀ χ _ hχ ih =>
      obtain ⟨M', hM', hs', hmem, hv'⟩ := ih fun τ hτ => hvM τ (List.mem_cons_of_mem _ hτ)
      rcases List.mem_append.1 hχ with hΓ | hΔ'
      · exact hcons (hM'.hyp hΓ) hs' hmem hv' (hvM χ List.mem_cons_self)
      · exact ⟨M', hM', hs'.trans (by simp only [proofSize_cons]; omega),
          List.forall_mem_cons.2 ⟨List.mem_append_right _ (hΔ χ hΔ'), hmem⟩, hv'⟩
    | @ax M₀ χ _ hax ih =>
      obtain ⟨M', hM', hs', hmem, hv'⟩ := ih fun τ hτ => hvM τ (List.mem_cons_of_mem _ hτ)
      exact hcons (hM'.ax hax) hs' hmem hv' (hvM χ List.mem_cons_self)
    | @mp M₀ χ τ _ h₁ h₂ ih =>
      obtain ⟨M', hM', hs', hmem, hv'⟩ := ih fun ξ hξ => hvM ξ (List.mem_cons_of_mem _ hξ)
      exact hcons (hM'.mp (hmem _ h₁) (hmem _ h₂)) hs' hmem hv' (hvM τ List.mem_cons_self)
  obtain ⟨M', hM', hs', hmem, hv'⟩ := hreplay M hM hvM
  refine ⟨M', hM', hs'.trans hsM, hmem ψ hψM, fun χ hχ => ?_⟩
  exact (List.mem_append.1 hχ).elim (hv' χ) (hLv χ)

end SizedCombinators

/-! ### Cook's constant-size local derivation blocks -/

section CookBlocks

variable {V : Type*}

/-- Extract both directions `v → a ∨ (b ∧ c)` and `a ∨ (b ∧ c) → v` from Cook's extension axiom
`v ↔ a ∨ (b ∧ c)`, each in symbol size `≤ 46`. -/
private theorem dExtIff {P : V → Prop} {Γ : List (Formula V)} {v a b c : V}
    (hv : P v) (ha : P a) (hb : P b) (hc : P c)
    (hext : Formula.iff (var v) (.or (var a) (.and (var b) (var c))) ∈ Γ) :
    DerivesInOn P Γ (imp (var v) (.or (var a) (.and (var b) (var c)))) 46 ∧
    DerivesInOn P Γ (imp (.or (var a) (.and (var b) (var c))) (var v)) 46 := by
  have hvv : ValidVars P (var v) := validVars_var hv
  have hψ : ValidVars P (.or (var a) (.and (var b) (var c))) := by
    simp [validVars_or, validVars_and, validVars_var ha, validVars_var hb, validVars_var hc]
  have hE := dHyp (P := P) hext (by simp [validVars_iff, hvv, hψ])
  refine ⟨((dAx (P := P) (Γ := Γ) (.andElimL (imp (var v) (.or (var a) (.and (var b) (var c))))
      (imp (.or (var a) (.and (var b) (var c))) (var v)))
      (by simp [validVars_imp, validVars_and, hvv, hψ])).dMp hE).mono ?_,
    ((dAx (P := P) (Γ := Γ) (.andElimR (imp (var v) (.or (var a) (.and (var b) (var c))))
      (imp (.or (var a) (.and (var b) (var c))) (var v)))
      (by simp [validVars_imp, validVars_and, hvv, hψ])).dMp hE).mono ?_⟩ <;>
  · simp only [Formula.size_iff, Proposition.size]
    omega

/-- From `v ↔ a ∨ (b ∧ c)` (on atoms), derive `¬v → ¬a` in constant symbol size `≤ 3000`. -/
private theorem dExtToNotA {P : V → Prop} {Γ : List (Formula V)} {v a b c : V}
    (hv : P v) (ha : P a) (hb : P b) (hc : P c)
    (hext : Formula.iff (var v) (.or (var a) (.and (var b) (var c))) ∈ Γ) :
    DerivesInOn P Γ (imp (Proposition.neg (var v)) (Proposition.neg (var a))) 3000 := by
  have hR := (dExtIff (P := P) hv ha hb hc hext).2
  have hI := dAx (P := P) (Γ := Γ) (.orIntroL (var a) (.and (var b) (var c)))
    (by simp [validVars_imp, validVars_or, validVars_and, validVars_var ha, validVars_var hb,
      validVars_var hc])
  refine (dCompL (⊥ : Formula V) (validVars_bot P) (dTrans hI hR)).mono ?_
  simp only [Proposition.size]
  omega

/-- From `v ↔ a ∨ (b ∧ c)` (on atoms), derive `b → ¬v → ¬c` in constant symbol size `≤ 12000`. -/
private theorem dExtToNotC {P : V → Prop} {Γ : List (Formula V)} {v a b c : V}
    (hv : P v) (ha : P a) (hb : P b) (hc : P c)
    (hext : Formula.iff (var v) (.or (var a) (.and (var b) (var c))) ∈ Γ) :
    DerivesInOn P Γ (imp (var b) (imp (Proposition.neg (var v)) (Proposition.neg (var c))))
      12000 := by
  have hR := (dExtIff (P := P) hv ha hb hc hext).2
  have hI := dAx (P := P) (Γ := Γ) (.orIntroR (var a) (.and (var b) (var c)))
    (by simp [validVars_imp, validVars_or, validVars_and, validVars_var ha, validVars_var hb,
      validVars_var hc])
  have hAi := dAx (P := P) (Γ := Γ) (.andIntro (var b) (var c))
    (by simp [validVars_imp, validVars_and, validVars_var hb, validVars_var hc])
  have hbc_v := dTrans hAi (dCompR (var c) (validVars_var hc) (dTrans hI hR))
  refine (dTrans hbc_v (dCompLScheme (var c) (var v) ⊥ (validVars_var hc) (validVars_var hv)
    (validVars_bot P))).mono ?_
  simp only [Proposition.size]
  omega

/-- Combine `X → (A → ⊥)` and `X → (B → ⊥)` into `X → (A ∨ B → ⊥)`. -/
private theorem dOrElimUnder {P : V → Prop} {Γ : List (Formula V)} {X A B : Formula V}
    {s₁ s₂ : ℕ} (h₁ : DerivesInOn P Γ (imp X (imp A ⊥)) s₁)
    (h₂ : DerivesInOn P Γ (imp X (imp B ⊥)) s₂) :
    DerivesInOn P Γ (imp X (imp (.or A B) ⊥))
      (s₁ + s₂ + 100 * (X.size + A.size + B.size) + 200) := by
  have hX := (validVars_imp.1 h₁.valid).1
  have hA := (validVars_imp.1 (validVars_imp.1 h₁.valid).2).1
  have hB := (validVars_imp.1 (validVars_imp.1 h₂.valid).2).1
  have hbot := validVars_bot P
  have hor := dAx (P := P) (Γ := Γ) (.orElim A B ⊥)
    (by simp [validVars_imp, validVars_or, hA, hB, hbot])
  have hs := dAx (P := P) (Γ := Γ) (.s X (imp B ⊥) (imp (.or A B) ⊥))
    (by simp [validVars_imp, validVars_or, hX, hA, hB, hbot])
  refine ((hs.dMp (dTrans h₁ hor)).dMp h₂).mono ?_
  simp only [Proposition.size]
  omega

/-- Constant-size Cook hole-clause step: from two extension axioms
`v₁ ↔ a₁ ∨ (b₁ ∧ c)` and `v₂ ↔ a₂ ∨ (b₂ ∧ c)` and the four level-`(m+1)` hole clauses
`a₁ → a₂ → ⊥`, `a₁ → c → ⊥`, `a₂ → c → ⊥`, `b₁ → b₂ → ⊥`, derive `v₁ → v₂ → ⊥` in symbol size
`≤ 60000`. -/
private theorem dCookHoleStep {P : V → Prop} {Γ : List (Formula V)} {v₁ v₂ a₁ a₂ b₁ b₂ c : V}
    (hv₁ : P v₁) (hv₂ : P v₂) (ha₁ : P a₁) (ha₂ : P a₂) (hb₁ : P b₁) (hb₂ : P b₂) (hc : P c)
    (hext₁ : Formula.iff (var v₁) (.or (var a₁) (.and (var b₁) (var c))) ∈ Γ)
    (hext₂ : Formula.iff (var v₂) (.or (var a₂) (.and (var b₂) (var c))) ∈ Γ)
    (hh₁ : imp (var a₁) (imp (var a₂) ⊥) ∈ Γ)
    (hh₂ : imp (var a₁) (imp (var c) ⊥) ∈ Γ)
    (hh₃ : imp (var a₂) (imp (var c) ⊥) ∈ Γ)
    (hh₄ : imp (var b₁) (imp (var b₂) ⊥) ∈ Γ) :
    DerivesInOn P Γ (imp (var v₁) (imp (var v₂) ⊥)) 60000 := by
  have p_a₁ : ValidVars P (var a₁) := validVars_var ha₁
  have p_a₂ : ValidVars P (var a₂) := validVars_var ha₂
  have p_b₁ : ValidVars P (var b₁) := validVars_var hb₁
  have p_b₂ : ValidVars P (var b₂) := validVars_var hb₂
  have p_c : ValidVars P (var c) := validVars_var hc
  have p_bot : ValidVars P (⊥ : Formula V) := validVars_bot P
  set B₁ : Formula V := .and (var b₁) (var c)
  set B₂ : Formula V := .and (var b₂) (var c)
  set D₂ : Formula V := .or (var a₂) B₂
  have p_B₁ : ValidVars P B₁ := by simp [B₁, validVars_and, p_b₁, p_c]
  have p_D₂ : ValidVars P D₂ := by simp [D₂, B₂, validVars_or, validVars_and, p_a₂, p_b₂, p_c]
  have hv₁D₁ := (dExtIff (P := P) hv₁ ha₁ hb₁ hc hext₁).1
  have hv₂D₂ := (dExtIff (P := P) hv₂ ha₂ hb₂ hc hext₂).1
  -- Branch 1: `a₁ → D₂ → ⊥`
  have h11 := dHyp (P := P) hh₁ (by simp [validVars_imp, p_a₁, p_a₂, p_bot])
  have hB₂c := dAx (P := P) (Γ := Γ) (.andElimR (var b₂) (var c))
    (by simp [validVars_imp, validVars_and, p_b₂, p_c])
  have h12 := dTrans (dHyp (P := P) hh₂ (by simp [validVars_imp, p_a₁, p_c, p_bot]))
    (dCompL (⊥ : Formula V) p_bot hB₂c)
  have hbranch₁ := dOrElimUnder h11 h12
  -- Branch 2: `B₁ → D₂ → ⊥`
  have hB₁c := dAx (P := P) (Γ := Γ) (.andElimR (var b₁) (var c))
    (by simp [validVars_imp, validVars_and, p_b₁, p_c])
  have h21 := dTrans hB₁c (dFlip (dHyp (P := P) hh₃ (by simp [validVars_imp, p_a₂, p_c, p_bot])))
  have hB₁b := dAx (P := P) (Γ := Γ) (.andElimL (var b₁) (var c))
    (by simp [validVars_imp, validVars_and, p_b₁, p_c])
  have hB₂b := dAx (P := P) (Γ := Γ) (.andElimL (var b₂) (var c))
    (by simp [validVars_imp, validVars_and, p_b₂, p_c])
  have h22 := dTrans (dTrans hB₁b (dHyp (P := P) hh₄ (by simp [validVars_imp, p_b₁, p_b₂, p_bot])))
    (dCompL (⊥ : Formula V) p_bot hB₂b)
  have hbranch₂ := dOrElimUnder h21 h22
  -- Combine `a₁ → D₂ → ⊥` and `B₁ → D₂ → ⊥`, then precompose with `v₁ → D₁` and `v₂ → D₂`
  have hor₁ := dAx (P := P) (Γ := Γ) (.orElim (var a₁) B₁ (imp D₂ ⊥))
    (by simp [validVars_imp, validVars_or, p_a₁, p_B₁, p_D₂, p_bot])
  have hD₁D₂ := (hor₁.dMp hbranch₁).dMp hbranch₂
  refine (dTrans (dTrans hv₁D₁ hD₁D₂) (dCompL (⊥ : Formula V) p_bot hv₂D₂)).mono ?_
  simp only [D₂, B₁, B₂, Proposition.size]
  omega

/-- Constant-size base case at `m = 1`: from `¬¬v₀`, `¬¬v₁`, and `v₀ → v₁ → ⊥`, derive `⊥` in
symbol size `≤ 100`. -/
private theorem dBaseOne {P : V → Prop} {Γ : List (Formula V)} {v₀ v₁ : V}
    (hv₀ : P v₀) (hv₁ : P v₁)
    (hp₀ : imp (Proposition.neg (var v₀)) ⊥ ∈ Γ)
    (hp₁ : imp (Proposition.neg (var v₁)) ⊥ ∈ Γ)
    (hh : imp (var v₀) (imp (var v₁) ⊥) ∈ Γ) :
    DerivesInOn P Γ ⊥ 100 := by
  have p₀ : ValidVars P (var v₀) := validVars_var hv₀
  have p₁ : ValidVars P (var v₁) := validVars_var hv₁
  have p_bot : ValidVars P (⊥ : Formula V) := validVars_bot P
  have h0 := (dAx (P := P) (Γ := Γ) (.dne (var v₀))
    (by simp [validVars_imp, p₀, p_bot])).dMp
    (dHyp (P := P) hp₀ (by simp [validVars_imp, p₀, p_bot]))
  have h1 := (dAx (P := P) (Γ := Γ) (.dne (var v₁))
    (by simp [validVars_imp, p₁, p_bot])).dMp
    (dHyp (P := P) hp₁ (by simp [validVars_imp, p₁, p_bot]))
  have hH := dHyp (P := P) hh (by simp [validVars_imp, p₀, p₁, p_bot])
  refine ((hH.dMp h0).dMp h1).mono ?_
  simp only [Proposition.size]
  omega

end CookBlocks

/-! ### Cook's extension pyramid for `PHP^{n+1}_n` -/

section CookPyramid

/-- The ambient variable type for Cook's `EF` refutation of `PHP^{n+1}_n`: original pigeonhole
atoms on the left, fresh extension atoms encoded in `ℕ` on the right. -/
private abbrev CookVar (n : ℕ) : Type := (Fin (n + 1) × Fin n) ⊕ ℕ

/-- The atom `p^m_{i, j}` at pyramid level `m` (`1 ≤ m ≤ n`), pigeon `i < m + 1`, hole `j < m`:
at level `m = n` this is the original variable `Sum.inl (i, j)`; at levels `m < n` it is the fresh
extension atom `Sum.inr (Nat.pair m (Nat.pair i j))`. -/
private def cookVar (n m i j : ℕ) : CookVar n :=
  if h : m = n ∧ i < n + 1 ∧ j < n then
    Sum.inl (⟨i, h.2.1⟩, ⟨j, h.2.2⟩)
  else
    Sum.inr (Nat.pair m (Nat.pair i j))

private theorem cookVar_top {n i j : ℕ} (hi : i < n + 1) (hj : j < n) :
    cookVar n n i j = Sum.inl (⟨i, hi⟩, ⟨j, hj⟩) := by
  simp [cookVar, hi, hj]

private theorem cookVar_ext {n m i j : ℕ} (hm : m < n) :
    cookVar n m i j = Sum.inr (Nat.pair m (Nat.pair i j)) := by
  have hne : m ≠ n := hm.ne
  simp [cookVar, hne]

/-- Variable-level predicate: every variable is either an original `Sum.inl` atom or an extension
atom at pyramid level `≥ m`. -/
private def VarLevelGe (n m : ℕ) : CookVar n → Prop
  | .inl _ => True
  | .inr code => m ≤ (Nat.unpair code).1

private theorem varLevelGe_cookVar {n m m' i j : ℕ} (hmm' : m ≤ m') :
    VarLevelGe n m (cookVar n m' i j) := by
  unfold cookVar
  split_ifs with h
  · trivial
  · simp [VarLevelGe, Nat.unpair_pair, hmm']

private theorem varLevelGe_mono {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {v : CookVar n}
    (hv : VarLevelGe n m₂ v) : VarLevelGe n m₁ v := by
  cases v with
  | inl _ => trivial
  | inr code => exact h.trans hv

private theorem not_varLevelGe_succ_cookVar {n m i j : ℕ} (hm : m < n) :
    ¬ VarLevelGe n (m + 1) (cookVar n m i j) := by
  rw [cookVar_ext hm]
  simp only [VarLevelGe, Nat.unpair_pair]
  omega

/-- Antecedent list `[¬p^m_{i, 0}, …, ¬p^m_{i, k-1}]` for pigeon `i` at pyramid level `m`. -/
private def pigeonAntecedents (n m k i : ℕ) : List (Formula (CookVar n)) :=
  (List.range k).map fun j => Proposition.neg (var (cookVar n m i j))

/-- Level-`m` pigeon formula `¬p^m_{i, 0} → ⋯ → ¬p^m_{i, m-1} → ⊥`. -/
private def pigeonFormula (n m i : ℕ) : Formula (CookVar n) :=
  imps (pigeonAntecedents n m m i) ⊥

/-- Level-`m` hole formula `p^m_{i, j} → p^m_{i', j} → ⊥`. -/
private def holeFormula (n m i i' j : ℕ) : Formula (CookVar n) :=
  imp (var (cookVar n m i j)) (imp (var (cookVar n m i' j)) ⊥)

/-- Cook's extension axiom at level `m < n` for pigeon `i < m + 1` and hole `j < m`:
`p^m_{i, j} ↔ p^{m+1}_{i, j} ∨ (p^{m+1}_{i, m} ∧ p^{m+1}_{m+1, j})`. -/
private def extFormula (n m i j : ℕ) : Formula (CookVar n) :=
  Formula.iff (var (cookVar n m i j))
    (.or (var (cookVar n (m + 1) i j))
      (.and (var (cookVar n (m + 1) i m)) (var (cookVar n (m + 1) (m + 1) j))))

private theorem validVars_size_pigeonAntecedents {n m₀ m k i : ℕ} (hm : m₀ ≤ m)
    {δ : Formula (CookVar n)} (hδ : δ ∈ pigeonAntecedents n m k i) :
    ValidVars (VarLevelGe n m₀) δ ∧ δ.size ≤ 3 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hδ
  exact ⟨validVars_neg.2 (validVars_var (varLevelGe_cookVar hm)), by simp [size_neg, size_var]⟩

private theorem size_imps_pigeonAntecedents_le (n m k i : ℕ) (R : Formula (CookVar n)) :
    (imps (pigeonAntecedents n m k i) R).size ≤ 4 * k + R.size := by
  have h := size_imps_le (R := R) (B := 3) (Δ := pigeonAntecedents n m k i)
    fun _ hδ => (validVars_size_pigeonAntecedents le_rfl hδ).2
  have hlen : (pigeonAntecedents n m k i).length = k := by simp [pigeonAntecedents]
  rw [hlen] at h
  omega

private theorem pigeonFormula_succ_eq (n m i : ℕ) :
    pigeonFormula n (m + 1) i =
      imps (pigeonAntecedents n (m + 1) m i)
        (imp (Proposition.neg (var (cookVar n (m + 1) i m))) ⊥) := by
  simp only [pigeonFormula, pigeonAntecedents, List.range_succ, List.map_append,
    List.map_singleton, imps_append, imps_cons, imps_nil]

private theorem size_pigeonFormula (n m i : ℕ) : (pigeonFormula n m i).size ≤ 4 * m + 1 :=
  size_imps_pigeonAntecedents_le n m m i ⊥

private theorem size_extFormula (n m i j : ℕ) : (extFormula n m i j).size = 15 := rfl

private theorem validVars_pigeonFormula {n m₀ m i : ℕ} (hm : m₀ ≤ m) :
    ValidVars (VarLevelGe n m₀) (pigeonFormula n m i) :=
  validVars_imps (fun _ hδ => (validVars_size_pigeonAntecedents hm hδ).1) (validVars_bot _)

private theorem validVars_holeFormula {n m₀ m i i' j : ℕ} (hm : m₀ ≤ m) :
    ValidVars (VarLevelGe n m₀) (holeFormula n m i i' j) := by
  simp only [holeFormula, validVars_imp]
  exact ⟨validVars_var (varLevelGe_cookVar hm), validVars_var (varLevelGe_cookVar hm),
    validVars_bot _⟩

/-- The hypothesis list `Γ` of relabelled `PHP^{n+1}_n` clause formulas. -/
private def phpHyps (n : ℕ) : List (Formula (CookVar n)) :=
  ((CNF.pigeonhole (n + 1) n).relabel
    (Sum.inl : Fin (n + 1) × Fin n → CookVar n)).map Clause.toFormula

private theorem validVars_phpHyps (n m : ℕ) : ∀ γ ∈ phpHyps n, ValidVars (VarLevelGe n m) γ := by
  intro γ hγ v hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hγ
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
  have hvalid : ValidVars (VarLevelGe n m)
      (Clause.toFormula (d.relabel (Sum.inl : Fin (n + 1) × Fin n → CookVar n))) := by
    rw [Clause.toFormula]
    refine validVars_imps (fun δ hδ => ?_) (validVars_bot _)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hδ
    obtain ⟨⟨x, b⟩, -, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hl)
    cases b
    · exact validVars_var (P := VarLevelGe n m) trivial
    · exact validVars_neg.2 (validVars_var (P := VarLevelGe n m) trivial)
  exact hvalid v hv

private theorem pigeonFormula_top_mem_phpHyps {n i : ℕ} (hi : i < n + 1) :
    pigeonFormula n n i ∈ phpHyps n := by
  have hc : CNF.pigeonClause n ⟨i, hi⟩ ∈ CNF.pigeonhole (n + 1) n :=
    CNF.mem_pigeonhole.2 (.inl ⟨⟨i, hi⟩, rfl⟩)
  have hmem : ((CNF.pigeonClause n ⟨i, hi⟩).relabel
      (Sum.inl : Fin (n + 1) × Fin n → CookVar n)).toFormula ∈ phpHyps n :=
    List.mem_map_of_mem (List.mem_map_of_mem hc)
  convert hmem using 1
  have hnodup : ((CNF.pigeonClause n ⟨i, hi⟩).relabel
      (Sum.inl : Fin (n + 1) × Fin n → CookVar n)).Nodup := by
    rw [CNF.pigeonClause, Clause.relabel, List.map_map]
    refine (List.nodup_finRange n).map fun j₁ j₂ h => ?_
    simpa [Function.comp_def] using h
  rw [Clause.toFormula, hnodup.dedup, CNF.pigeonClause, Clause.relabel, List.map_map, List.map_map,
    pigeonFormula, pigeonAntecedents]
  congr 1
  refine List.ext_getElem (by simp) fun k hk₁ _ => ?_
  have hk : k < n := by simpa using hk₁
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Function.comp_apply,
    Prod.map_apply, id_eq, Literal.negFormula, ite_true]
  rw [cookVar_top hi hk]
  rfl

private theorem holeFormula_top_mem_phpHyps {n i i' j : ℕ} (hii' : i < i') (hi' : i' < n + 1)
    (hj : j < n) : holeFormula n n i i' j ∈ phpHyps n := by
  have hi : i < n + 1 := hii'.trans hi'
  have hc : CNF.holeClause (⟨i, hi⟩ : Fin (n + 1)) ⟨i', hi'⟩ ⟨j, hj⟩ ∈ CNF.pigeonhole (n + 1) n :=
    CNF.mem_pigeonhole.2 (.inr ⟨⟨i, hi⟩, ⟨i', hi'⟩, ⟨j, hj⟩, hii', rfl⟩)
  have hmem : ((CNF.holeClause (⟨i, hi⟩ : Fin (n + 1)) ⟨i', hi'⟩ ⟨j, hj⟩).relabel
      (Sum.inl : Fin (n + 1) × Fin n → CookVar n)).toFormula ∈ phpHyps n :=
    List.mem_map_of_mem (List.mem_map_of_mem hc)
  convert hmem using 1
  have hne : (Sum.inl ((⟨i, hi⟩ : Fin (n + 1)), (⟨j, hj⟩ : Fin n)) : CookVar n) ≠
      Sum.inl (⟨i', hi'⟩, ⟨j, hj⟩) := by
    intro h
    have := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj h)).1
    dsimp only at this
    omega
  have hnodup : ((CNF.holeClause (⟨i, hi⟩ : Fin (n + 1)) ⟨i', hi'⟩ ⟨j, hj⟩).relabel
      (Sum.inl : Fin (n + 1) × Fin n → CookVar n)).Nodup := by
    simp [CNF.holeClause, Clause.relabel, hne]
  rw [Clause.toFormula, hnodup.dedup]
  simp [CNF.holeClause, Clause.relabel, Literal.negFormula, holeFormula, cookVar_top hi hj,
    cookVar_top hi' hj]

/-- Add level-`m` Cook extension axioms for a duplicate-free list `ps` of `(i, j)` pairs onto an
`EF` proof whose existing atoms all satisfy `VarLevelGe n (m + 1)`. -/
private theorem add_ext_pairs {n m : ℕ} (hm : m < n) {L : List (Formula (CookVar n))}
    (hL : EF.IsProof (phpHyps n) ⊥ L) (hLv : ∀ χ ∈ L, ValidVars (VarLevelGe n (m + 1)) χ)
    (ps : List (ℕ × ℕ)) (hnodup : ps.Nodup) :
    ∃ L', EF.IsProof (phpHyps n) ⊥ (L' ++ L) ∧
      proofSize L' ≤ 15 * ps.length ∧
      (∀ p ∈ ps, extFormula n m p.1 p.2 ∈ L' ++ L) ∧
      (∀ χ ∈ L', ∀ v ∈ χ.atoms, VarLevelGe n (m + 1) v ∨
        ∃ p ∈ ps, v = cookVar n m p.1 p.2) := by
  induction ps with
  | nil => exact ⟨[], hL, by simp, by simp, by simp⟩
  | cons p ps ih =>
    obtain ⟨hp_notMem, hps_nodup⟩ := List.nodup_cons.1 hnodup
    obtain ⟨L', hL', hsz, hmem, hvars⟩ := ih hps_nodup
    have hfresh_rhs : cookVar n m p.1 p.2 ∉
        (Proposition.or (var (cookVar n (m + 1) p.1 p.2))
          (.and (var (cookVar n (m + 1) p.1 m)) (var (cookVar n (m + 1) (m + 1) p.2)))).atoms := by
      intro hmemv
      have hge : VarLevelGe n (m + 1) (cookVar n m p.1 p.2) := by
        simp only [Proposition.atoms, List.mem_append, List.mem_singleton] at hmemv
        rcases hmemv with heq | heq | heq <;> exact heq ▸ varLevelGe_cookVar le_rfl
      exact not_varLevelGe_succ_cookVar hm hge
    have hfresh_Γ : ∀ γ ∈ phpHyps n, cookVar n m p.1 p.2 ∉ γ.atoms := fun γ hγ hmemv =>
      not_varLevelGe_succ_cookVar hm (validVars_phpHyps n (m + 1) γ hγ _ hmemv)
    have hfresh_L : ∀ χ ∈ L' ++ L, cookVar n m p.1 p.2 ∉ χ.atoms := by
      intro χ hχ hmemv
      rcases List.mem_append.1 hχ with hχ | hχ
      · rcases hvars χ hχ _ hmemv with hge | ⟨q, hq, heq⟩
        · exact not_varLevelGe_succ_cookVar hm hge
        · rw [cookVar_ext hm, cookVar_ext hm] at heq
          have hpair := Nat.pair_eq_pair.1 (Sum.inr.inj heq)
          have hpair2 := Nat.pair_eq_pair.1 hpair.2
          exact hp_notMem ((Prod.ext hpair2.1 hpair2.2) ▸ hq)
      · exact not_varLevelGe_succ_cookVar hm (hLv χ hχ _ hmemv)
    refine ⟨extFormula n m p.1 p.2 :: L', hL'.ext hfresh_rhs hfresh_Γ (by simp [Proposition.atoms])
      hfresh_L, by simp only [proofSize_cons, size_extFormula, List.length_cons]; omega, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem q hq)
    · intro χ hχ v hv
      rcases List.mem_cons.1 hχ with rfl | hχ
      · simp only [extFormula, Formula.mem_atoms_iff, Proposition.atoms, List.mem_append,
          List.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨p, List.mem_cons_self, rfl⟩
        · exact Or.inl (varLevelGe_cookVar le_rfl)
        · exact Or.inl (varLevelGe_cookVar le_rfl)
        · exact Or.inl (varLevelGe_cookVar le_rfl)
      · rcases hvars χ hχ v hv with hv1 | ⟨q, hq, heq⟩
        · exact Or.inl hv1
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, heq⟩

/-- Add all level-`m` Cook extension axioms `(i, j) ∈ [0..m] × [0..m-1]` onto an `EF` proof whose
existing atoms all satisfy `VarLevelGe n (m + 1)`. -/
private theorem add_ext_layer {n m : ℕ} (hm : m < n) {L : List (Formula (CookVar n))}
    (hL : EF.IsProof (phpHyps n) ⊥ L) (hLv : ∀ χ ∈ L, ValidVars (VarLevelGe n (m + 1)) χ) :
    ∃ L', EF.IsProof (phpHyps n) ⊥ (L' ++ L) ∧
      proofSize L' ≤ 15 * (m + 1) * m ∧
      (∀ i j, i < m + 1 → j < m → extFormula n m i j ∈ L' ++ L) ∧
      (∀ χ ∈ L' ++ L, ValidVars (VarLevelGe n m) χ) := by
  let pairs : List (ℕ × ℕ) := (List.range (m + 1)).flatMap fun i => (List.range m).map (i, ·)
  have hpairs_nodup : pairs.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => List.nodup_range.map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun i _ i' _ hne p hp₁ hp₂ => ?_
    obtain ⟨j₁, -, rfl⟩ := List.mem_map.1 hp₁
    obtain ⟨j₂, -, h⟩ := List.mem_map.1 hp₂
    exact hne (Prod.mk.inj h).1.symm
  have hpairs_len : pairs.length = (m + 1) * m := by
    simp [pairs, List.length_flatMap, List.map_const']
  have hpairs_mem : ∀ i j, i < m + 1 → j < m → (i, j) ∈ pairs := fun i j hi hj =>
    List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩
  obtain ⟨L', hL', hsz, hmem, hvars⟩ := add_ext_pairs hm hL hLv pairs hpairs_nodup
  refine ⟨L', hL', by rw [hpairs_len] at hsz; nlinarith,
    fun i j hi hj => hmem (i, j) (hpairs_mem i j hi hj), fun χ hχ v hv => ?_⟩
  rcases List.mem_append.1 hχ with hχ | hχ
  · rcases hvars χ hχ v hv with hv1 | ⟨p, -, rfl⟩
    · exact varLevelGe_mono (Nat.le_succ m) hv1
    · exact varLevelGe_cookVar le_rfl
  · exact varLevelGe_mono (Nat.le_succ m) (hLv χ hχ v hv)

/-- Positive branch of Cook's pigeon-clause step: derive `imps Δm p^{m+1}_{i, m}` from the
level-`(m+1)` pigeon formula for `i` and the level-`m` extensions. -/
private theorem dCookPigeonStep_pos {n m i : ℕ} {Γ : List (Formula (CookVar n))}
    (hPi : pigeonFormula n (m + 1) i ∈ Γ)
    (hExt : ∀ j, j < m → extFormula n m i j ∈ Γ) :
    DerivesInOn (VarLevelGe n m) Γ
      (imps (pigeonAntecedents n m m i) (var (cookVar n (m + 1) i m)))
      (5000 * m ^ 2 + 15000 * m + 500) := by
  let P := VarLevelGe n m
  let Δm := pigeonAntecedents n m m i
  let Δi := pigeonAntecedents n (m + 1) m i
  let q : Formula (CookVar n) := var (cookVar n (m + 1) i m)
  have hq_v : ValidVars P q := validVars_var (varLevelGe_cookVar (Nat.le_succ m))
  have hΔm_v : ∀ δ ∈ Δm, ValidVars P δ ∧ δ.size ≤ 3 :=
    fun _ hδ => validVars_size_pigeonAntecedents le_rfl hδ
  have hΔm_len : Δm.length = m := by simp [Δm, pigeonAntecedents]
  have hsz_q : q.size = 1 := rfl
  have hsz_R1 : (imp (Proposition.neg q) ⊥).size = 5 := rfl
  have hsz_Δm_nnq : (imps Δm (imp (Proposition.neg q) ⊥)).size ≤ 4 * m + 5 :=
    size_imps_pigeonAntecedents_le n m m i _
  have hsz_Δm_q : (imps Δm q).size ≤ 4 * m + 1 :=
    size_imps_pigeonAntecedents_le n m m i q
  have hPi_eq : pigeonFormula n (m + 1) i = imps Δi (imp (Proposition.neg q) ⊥) :=
    pigeonFormula_succ_eq n m i
  have hmap₁ := dImpsMapImp (P := P) (Γ := Γ) (R := imp (Proposition.neg q) ⊥)
    (by simp [validVars_imp, hq_v, validVars_bot]) (B := 3) (s₀ := 3000) Δm Δi
    (by simp [Δm, Δi, pigeonAntecedents]) (fun δ hδ => (hΔm_v δ hδ).2)
    (fun _ hδ => (validVars_size_pigeonAntecedents le_rfl hδ).2) fun k hk => by
      have hk' : k < m := by simpa [Δm, pigeonAntecedents] using hk
      have h := dExtToNotA (P := P) (varLevelGe_cookVar le_rfl)
        (varLevelGe_cookVar (Nat.le_succ m)) (varLevelGe_cookVar (Nat.le_succ m))
        (varLevelGe_cookVar (Nat.le_succ m)) (hExt k hk')
      simpa [Δm, Δi, pigeonAntecedents, hk'] using h
  have hPi_hyp : DerivesInOn P Γ (imps Δi (imp (Proposition.neg q) ⊥)) (4 * (m + 1) + 1) :=
    (dHyp (P := P) (hPi_eq ▸ hPi) (hPi_eq ▸ validVars_pigeonFormula (Nat.le_succ m))).mono
      (by rw [← hPi_eq]; exact size_pigeonFormula n (m + 1) i)
  have hdne : DerivesInOn P Γ (imp (imp (Proposition.neg q) ⊥) q) 7 :=
    (dAx (P := P) (Γ := Γ) (.dne q) (by simp [validVars_imp, hq_v, validVars_bot])).mono
      (by rw [size_imp, hsz_R1, hsz_q])
  refine ((dImpsMapRight hdne (B := 3) Δm hΔm_v).dMp (hmap₁.dMp hPi_hyp)).mono ?_
  simp only [hΔm_len, hsz_q, hsz_R1] at *
  nlinarith

/-- Negative branch of Cook's pigeon-clause step: derive `p^{m+1}_{i, m} → imps Δm ⊥` from the
level-`(m+1)` last-pigeon formula, the hole clause for `(i, m + 1, m)`, and the level-`m`
extensions. -/
private theorem dCookPigeonStep_neg {n m i : ℕ} {Γ : List (Formula (CookVar n))}
    (hPm : pigeonFormula n (m + 1) (m + 1) ∈ Γ)
    (hHm : holeFormula n (m + 1) i (m + 1) m ∈ Γ)
    (hExt : ∀ j, j < m → extFormula n m i j ∈ Γ) :
    DerivesInOn (VarLevelGe n m) Γ
      (imp (var (cookVar n (m + 1) i m)) (imps (pigeonAntecedents n m m i) ⊥))
      (20000 * m ^ 2 + 67000 * m + 2000) := by
  let P := VarLevelGe n m
  let Δm := pigeonAntecedents n m m i
  let Δlast := pigeonAntecedents n (m + 1) m (m + 1)
  let q : Formula (CookVar n) := var (cookVar n (m + 1) i m)
  let qLast : Formula (CookVar n) := var (cookVar n (m + 1) (m + 1) m)
  have hqL_v : ValidVars P qLast := validVars_var (varLevelGe_cookVar (Nat.le_succ m))
  have hΔm_len : Δm.length = m := by simp [Δm, pigeonAntecedents]
  have hsz_q : q.size = 1 := rfl
  have hsz_R2 : (imp (Proposition.neg qLast) ⊥).size = 5 := rfl
  have hsz_Δm_bot : (imps Δm ⊥).size ≤ 4 * m + 1 := size_imps_pigeonAntecedents_le n m m i ⊥
  have hPm_eq : pigeonFormula n (m + 1) (m + 1) = imps Δlast (imp (Proposition.neg qLast) ⊥) :=
    pigeonFormula_succ_eq n m (m + 1)
  have hH_hyp : DerivesInOn P Γ (imp q (Proposition.neg qLast)) 5 :=
    (dHyp (P := P) hHm (validVars_holeFormula (Nat.le_succ m))).mono
      (by simp [holeFormula, size_imp, Proposition.size])
  have hR_under : DerivesInOn P Γ (imp q (imp (imp (Proposition.neg qLast) ⊥) ⊥)) 1200 := by
    have h1 := dFlip (dId (P := P) (Γ := Γ) (imp (Proposition.neg qLast) ⊥)
      (by simp [validVars_imp, hqL_v, validVars_bot]))
    refine (dTrans hH_hyp h1).mono ?_
    have hsz_nqL : (Proposition.neg qLast).size = 3 := rfl
    have hsz_f : (imp (imp (Proposition.neg qLast) ⊥) ⊥).size = 7 := rfl
    rw [hsz_q, hsz_R2, hsz_nqL, hsz_f, size_bot]
    omega
  have hmap₂ := dImpsMapImpUnder (P := P) (Γ := Γ) (q := q) (R := imp (Proposition.neg qLast) ⊥)
    (B := 3) (s₀ := 12000) (sR := 1200) hR_under Δm Δlast
    (by simp [Δm, Δlast, pigeonAntecedents])
    (fun _ hδ => (validVars_size_pigeonAntecedents le_rfl hδ).2)
    (fun _ hδ => (validVars_size_pigeonAntecedents le_rfl hδ).2) fun k hk => by
      simp only [Δm, Δlast, pigeonAntecedents, List.getElem_map, List.getElem_range]
      exact dExtToNotC (P := P) (varLevelGe_cookVar le_rfl)
        (varLevelGe_cookVar (Nat.le_succ m)) (varLevelGe_cookVar (Nat.le_succ m))
        (varLevelGe_cookVar (Nat.le_succ m))
        (hExt k (by simpa [Δm, pigeonAntecedents] using hk))
  have hPm_hyp : DerivesInOn P Γ (imps Δlast (imp (Proposition.neg qLast) ⊥)) (4 * (m + 1) + 1) :=
    (dHyp (P := P) (hPm_eq ▸ hPm) (hPm_eq ▸ validVars_pigeonFormula (Nat.le_succ m))).mono
      (by rw [← hPm_eq]; exact size_pigeonFormula n (m + 1) (m + 1))
  refine ((dFlip hmap₂).dMp hPm_hyp).mono ?_
  have hsz_Pm : (imps Δlast (imp (Proposition.neg qLast) ⊥)).size ≤ 4 * (m + 1) + 1 := by
    rw [← hPm_eq]
    exact size_pigeonFormula n (m + 1) (m + 1)
  simp only [hΔm_len, hsz_q, hsz_R2, size_imp] at *
  nlinarith

/-- Derive a single level-`m` pigeon formula `pigeonFormula n m i` (`i < m + 1`) from the level-`m`
extension axioms and level-`(m+1)` PHP formulas, in symbol size `≤ 60000 * (m + 1)²`. -/
private theorem dCookPigeonStep {n m i : ℕ} {Γ : List (Formula (CookVar n))}
    (hPi : pigeonFormula n (m + 1) i ∈ Γ)
    (hPm : pigeonFormula n (m + 1) (m + 1) ∈ Γ)
    (hHm : holeFormula n (m + 1) i (m + 1) m ∈ Γ)
    (hExt : ∀ j, j < m → extFormula n m i j ∈ Γ) :
    DerivesInOn (VarLevelGe n m) Γ (pigeonFormula n m i) (60000 * (m + 1) ^ 2) := by
  have hΔm_q := dCookPigeonStep_pos hPi hExt
  have hq_Δm_bot := dCookPigeonStep_neg hPm hHm hExt
  have hq_v : ValidVars (VarLevelGe n m) (var (cookVar n (m + 1) i m)) :=
    validVars_var (varLevelGe_cookVar (Nat.le_succ m))
  have hΔm_qbot := (dImpsSwapScheme (P := VarLevelGe n m) (Γ := Γ) (var (cookVar n (m + 1) i m)) ⊥
    hq_v (validVars_bot _) (B := 3) (pigeonAntecedents n m m i)
    (fun _ hδ => validVars_size_pigeonAntecedents le_rfl hδ)).dMp hq_Δm_bot
  have hΔm_bot := ((dImpsDist (P := VarLevelGe n m) (Γ := Γ) (var (cookVar n (m + 1) i m)) ⊥
    hq_v (validVars_bot _) (B := 3) (pigeonAntecedents n m m i)
    (fun _ hδ => validVars_size_pigeonAntecedents le_rfl hδ)).dMp hΔm_qbot).dMp hΔm_q
  have h1 := size_imps_pigeonAntecedents_le n m m i (var (cookVar n (m + 1) i m))
  have h2 := size_imps_pigeonAntecedents_le n m m i (imp (var (cookVar n (m + 1) i m)) ⊥)
  have h3 := size_imps_pigeonAntecedents_le n m m i ⊥
  have hlen : (pigeonAntecedents n m m i).length = m := by simp [pigeonAntecedents]
  refine hΔm_bot.mono ?_
  simp only [hlen, size_var, size_imp, size_bot] at *
  nlinarith

/-- Ordered triples `(i, i', j)` with `i < i' < m + 1` and `j < m`. -/
private def holeTriples (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (m + 1)).flatMap fun i =>
    ((List.range (m + 1)).filter (i < ·)).flatMap fun i' =>
      (List.range m).map fun j => (i, i', j)

private theorem length_holeTriples_le (m : ℕ) : (holeTriples m).length ≤ (m + 1) * (m + 1) * m := by
  have h1 : (holeTriples m).length ≤ (m + 1) * ((m + 1) * m) := by
    refine (List.length_flatMap_le (k := (m + 1) * m) fun i _ => ?_).trans_eq (by simp)
    refine (List.length_flatMap_le (k := m) fun i' _ => by simp).trans ?_
    exact Nat.mul_le_mul_right m ((List.length_filter_le _ _).trans (by simp))
  linarith

private theorem mem_holeTriples {m i i' j : ℕ} :
    (i, i', j) ∈ holeTriples m ↔ i < i' ∧ i' < m + 1 ∧ j < m := by
  simp only [holeTriples, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, -, b, ⟨hb, hab⟩, c, hc, rfl, rfl, rfl⟩
    exact ⟨hab, hb, hc⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨i, h1.trans h2, i', ⟨h2, h1⟩, j, h3, rfl, rfl, rfl⟩

/-- Derive level-`m` hole formulas for every triple in `ts` on top of an `EF` prefix containing the
level-`m` extension axioms and level-`(m+1)` hole formulas. -/
private theorem derive_hole_layer {n m : ℕ} {L₀ : List (Formula (CookVar n))}
    (hL₀ : EF.IsProof (phpHyps n) ⊥ L₀) (hv₀ : ∀ χ ∈ L₀, ValidVars (VarLevelGe n m) χ)
    (hExt : ∀ i j, i < m + 1 → j < m → extFormula n m i j ∈ L₀)
    (hH : ∀ i i' j, i < i' → i' < m + 2 → j < m + 1 → holeFormula n (m + 1) i i' j ∈ L₀)
    (ts : List (ℕ × ℕ × ℕ)) (hts : ∀ t ∈ ts, t.1 < t.2.1 ∧ t.2.1 < m + 1 ∧ t.2.2 < m) :
    ∃ L_h, EF.IsProof (phpHyps n) ⊥ (L_h ++ L₀) ∧
      proofSize L_h ≤ 60000 * ts.length ∧
      (∀ χ ∈ L_h ++ L₀, ValidVars (VarLevelGe n m) χ) ∧
      (∀ t ∈ ts, holeFormula n m t.1 t.2.1 t.2.2 ∈ L_h ++ L₀) := by
  induction ts with
  | nil => exact ⟨[], hL₀, by simp, hv₀, by simp⟩
  | cons t ts ih =>
    obtain ⟨h1, h2, h3⟩ := hts t List.mem_cons_self
    obtain ⟨L_h, hLh, hszh, hvh, hmemh⟩ := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
    set Δ : List (Formula (CookVar n)) :=
      [extFormula n m t.1 t.2.2, extFormula n m t.2.1 t.2.2,
       holeFormula n (m + 1) t.1 t.2.1 t.2.2, holeFormula n (m + 1) t.1 (m + 1) t.2.2,
       holeFormula n (m + 1) t.2.1 (m + 1) t.2.2, holeFormula n (m + 1) t.1 t.2.1 m]
    have hΔ : ∀ δ ∈ Δ, δ ∈ L_h ++ L₀ := by
      intro δ hδ
      simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_append_right _ (hExt t.1 t.2.2 (h1.trans h2) h3)
      · exact List.mem_append_right _ (hExt t.2.1 t.2.2 h2 h3)
      · exact List.mem_append_right _ (hH t.1 t.2.1 t.2.2 h1 (by omega) (by omega))
      · exact List.mem_append_right _ (hH t.1 (m + 1) t.2.2 (by omega) (by omega) (by omega))
      · exact List.mem_append_right _ (hH t.2.1 (m + 1) t.2.2 (by omega) (by omega) (by omega))
      · exact List.mem_append_right _ (hH t.1 t.2.1 m h1 (by omega) (by omega))
    have hder := dCookHoleStep (P := VarLevelGe n m) (Γ := phpHyps n ++ Δ)
      (v₁ := cookVar n m t.1 t.2.2) (v₂ := cookVar n m t.2.1 t.2.2)
      (a₁ := cookVar n (m + 1) t.1 t.2.2) (a₂ := cookVar n (m + 1) t.2.1 t.2.2)
      (b₁ := cookVar n (m + 1) t.1 m) (b₂ := cookVar n (m + 1) t.2.1 m)
      (c := cookVar n (m + 1) (m + 1) t.2.2)
      (varLevelGe_cookVar le_rfl) (varLevelGe_cookVar le_rfl)
      (varLevelGe_cookVar (Nat.le_succ m)) (varLevelGe_cookVar (Nat.le_succ m))
      (varLevelGe_cookVar (Nat.le_succ m)) (varLevelGe_cookVar (Nat.le_succ m))
      (varLevelGe_cookVar (Nat.le_succ m))
      (List.mem_append_right _ (by simp [Δ, extFormula]))
      (List.mem_append_right _ (by simp [Δ, extFormula]))
      (List.mem_append_right _ (by simp [Δ, holeFormula]))
      (List.mem_append_right _ (by simp [Δ, holeFormula]))
      (List.mem_append_right _ (by simp [Δ, holeFormula]))
      (List.mem_append_right _ (by simp [Δ, holeFormula]))
    obtain ⟨M', hM', hsM', hmemM', hvM'⟩ := ef_cut_on hLh hvh hΔ hder
    refine ⟨M' ++ L_h, by simpa [List.append_assoc] using hM',
      by simp only [proofSize_append, List.length_cons]; omega,
      by simpa [List.append_assoc] using hvM', fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · simpa [holeFormula, List.append_assoc] using hmemM'
    · simpa [List.append_assoc] using List.mem_append_right M' (hmemh u hu)

/-- Derive level-`m` pigeon formulas for every `i ∈ is` on top of an `EF` prefix containing the
level-`m` extension axioms and level-`(m+1)` pigeon and hole formulas. -/
private theorem derive_pigeon_layer {n m : ℕ} {L₀ : List (Formula (CookVar n))}
    (hL₀ : EF.IsProof (phpHyps n) ⊥ L₀) (hv₀ : ∀ χ ∈ L₀, ValidVars (VarLevelGe n m) χ)
    (hExt : ∀ i j, i < m + 1 → j < m → extFormula n m i j ∈ L₀)
    (hP : ∀ i, i < m + 2 → pigeonFormula n (m + 1) i ∈ L₀)
    (hH : ∀ i i' j, i < i' → i' < m + 2 → j < m + 1 → holeFormula n (m + 1) i i' j ∈ L₀)
    (is : List ℕ) (his : ∀ i ∈ is, i < m + 1) :
    ∃ L_p, EF.IsProof (phpHyps n) ⊥ (L_p ++ L₀) ∧
      proofSize L_p ≤ 60000 * (m + 1) ^ 2 * is.length ∧
      (∀ χ ∈ L_p ++ L₀, ValidVars (VarLevelGe n m) χ) ∧
      (∀ i ∈ is, pigeonFormula n m i ∈ L_p ++ L₀) := by
  induction is with
  | nil => exact ⟨[], hL₀, by simp, hv₀, by simp⟩
  | cons i is ih =>
    have hi : i < m + 1 := his i List.mem_cons_self
    obtain ⟨L_p, hLp, hszp, hvp, hmemp⟩ := ih fun k hk => his k (List.mem_cons_of_mem _ hk)
    set Δ : List (Formula (CookVar n)) :=
      pigeonFormula n (m + 1) i :: pigeonFormula n (m + 1) (m + 1) ::
        holeFormula n (m + 1) i (m + 1) m ::
        (List.range m).map fun j => extFormula n m i j
    have hΔ : ∀ δ ∈ Δ, δ ∈ L_p ++ L₀ := by
      intro δ hδ
      simp only [Δ, List.mem_cons, List.mem_map, List.mem_range] at hδ
      rcases hδ with rfl | rfl | rfl | ⟨j, hj, rfl⟩
      · exact List.mem_append_right _ (hP i (by omega))
      · exact List.mem_append_right _ (hP (m + 1) (by omega))
      · exact List.mem_append_right _ (hH i (m + 1) m (by omega) (by omega) (by omega))
      · exact List.mem_append_right _ (hExt i j hi hj)
    have hder := dCookPigeonStep (n := n) (m := m) (i := i) (Γ := phpHyps n ++ Δ)
      (List.mem_append_right _ (by simp [Δ]))
      (List.mem_append_right _ (by simp [Δ]))
      (List.mem_append_right _ (by simp [Δ]))
      (fun j hj => List.mem_append_right _ (by
        simp only [Δ, List.mem_cons, List.mem_map, List.mem_range]
        exact Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))))
    obtain ⟨M', hM', hsM', hmemM', hvM'⟩ := ef_cut_on hLp hvp hΔ hder
    refine ⟨M' ++ L_p, by simpa [List.append_assoc] using hM',
      by simp only [proofSize_append, List.length_cons]; nlinarith,
      by simpa [List.append_assoc] using hvM', fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · simpa [List.append_assoc] using hmemM'
    · simpa [List.append_assoc] using List.mem_append_right M' (hmemp k hk)

/-- One full downward pyramid step from level `m + 1` to level `m` (`m < n`), deriving all
level-`m` pigeon and hole formulas in symbol size `≤ 150000 * (m + 1)³`. -/
private theorem cook_level_step {n m : ℕ} (hm : m < n) {L : List (Formula (CookVar n))}
    (hL : EF.IsProof (phpHyps n) ⊥ L) (hLv : ∀ χ ∈ L, ValidVars (VarLevelGe n (m + 1)) χ)
    (hP : ∀ i, i < m + 2 → pigeonFormula n (m + 1) i ∈ L)
    (hH : ∀ i i' j, i < i' → i' < m + 2 → j < m + 1 → holeFormula n (m + 1) i i' j ∈ L) :
    ∃ L', EF.IsProof (phpHyps n) ⊥ (L' ++ L) ∧
      proofSize L' ≤ 150000 * (m + 1) ^ 3 ∧
      (∀ χ ∈ L' ++ L, ValidVars (VarLevelGe n m) χ) ∧
      (∀ i, i < m + 1 → pigeonFormula n m i ∈ L' ++ L) ∧
      (∀ i i' j, i < i' → i' < m + 1 → j < m → holeFormula n m i i' j ∈ L' ++ L) := by
  obtain ⟨L_ext, hL_ext, hsz_ext, hmem_ext, hv_ext⟩ := add_ext_layer hm hL hLv
  have hP_ext : ∀ i, i < m + 2 → pigeonFormula n (m + 1) i ∈ L_ext ++ L :=
    fun i hi => List.mem_append_right _ (hP i hi)
  have hH_ext : ∀ i i' j, i < i' → i' < m + 2 → j < m + 1 →
      holeFormula n (m + 1) i i' j ∈ L_ext ++ L :=
    fun i i' j h1 h2 h3 => List.mem_append_right _ (hH i i' j h1 h2 h3)
  obtain ⟨L_h, hLh, hszh, hvh, hmemh⟩ := derive_hole_layer hL_ext hv_ext hmem_ext hH_ext
    (holeTriples m) fun ⟨_, _, _⟩ ht => mem_holeTriples.1 ht
  obtain ⟨L_p, hLp, hszp, hvp, hmemp⟩ := derive_pigeon_layer hLh hvh
    (fun i j hi hj => List.mem_append_right _ (hmem_ext i j hi hj))
    (fun i hi => List.mem_append_right _ (hP_ext i hi))
    (fun i i' j h1 h2 h3 => List.mem_append_right _ (hH_ext i i' j h1 h2 h3))
    (List.range (m + 1)) (fun _ h => List.mem_range.1 h)
  refine ⟨L_p ++ L_h ++ L_ext, by simpa [List.append_assoc] using hLp, ?_,
    by simpa [List.append_assoc] using hvp,
    fun i hi => by simpa [List.append_assoc] using hmemp i (List.mem_range.2 hi),
    fun i i' j h1 h2 h3 => by
      have hm1 := hmemh (i, i', j) (mem_holeTriples.2 ⟨h1, h2, h3⟩)
      simpa [List.append_assoc] using List.mem_append_right L_p hm1⟩
  have htriples_len := length_holeTriples_le m
  have htriples_cube : (holeTriples m).length ≤ (m + 1) ^ 3 := by nlinarith
  simp only [proofSize_append, List.length_range] at hszp ⊢
  nlinarith

/-- Build the top-level `EF` hypothesis prefix containing all level-`n` pigeon and hole formulas
in symbol size `≤ 10 * (n + 1)³`. -/
private theorem init_top_layer (n : ℕ) :
    ∃ L, EF.IsProof (phpHyps n) ⊥ L ∧
      proofSize L ≤ 10 * (n + 1) ^ 3 ∧
      (∀ χ ∈ L, ValidVars (VarLevelGe n n) χ) ∧
      (∀ i, i < n + 1 → pigeonFormula n n i ∈ L) ∧
      (∀ i i' j, i < i' → i' < n + 1 → j < n → holeFormula n n i i' j ∈ L) := by
  let pigs : List (Formula (CookVar n)) := (List.range (n + 1)).map (pigeonFormula n n)
  let holes : List (Formula (CookVar n)) :=
    (holeTriples n).map fun t => holeFormula n n t.1 t.2.1 t.2.2
  have hadd : ∀ (fs : List (Formula (CookVar n))), (∀ f ∈ fs, f ∈ phpHyps n) →
      EF.IsProof (phpHyps n) ⊥ fs := by
    intro fs hfs
    induction fs with
    | nil => exact .nil
    | cons f fs ih =>
      exact (ih fun g hg => hfs g (List.mem_cons_of_mem _ hg)).hyp (hfs f List.mem_cons_self)
  have hmem_hyps : ∀ f ∈ pigs ++ holes, f ∈ phpHyps n := by
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
      exact pigeonFormula_top_mem_phpHyps (List.mem_range.1 hi)
    · obtain ⟨⟨i, i', j⟩, ht, rfl⟩ := List.mem_map.1 hf
      obtain ⟨h1, h2, h3⟩ := mem_holeTriples.1 ht
      exact holeFormula_top_mem_phpHyps h1 h2 h3
  have hsz_pigs : proofSize pigs ≤ (n + 1) * (4 * n + 1) := by
    have h := proofSize_le_mul (L := pigs) (w := 4 * n + 1) fun f hf => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
      exact size_pigeonFormula n n i
    simpa [pigs] using h
  have hholes_len : holes.length ≤ (n + 1) * (n + 1) * n := by
    simpa [holes] using length_holeTriples_le n
  have hsz_holes : proofSize holes ≤ 5 * ((n + 1) * (n + 1) * n) := by
    have h := proofSize_le_mul (L := holes) (w := 5) fun f hf => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hf
      exact le_rfl
    nlinarith
  refine ⟨pigs ++ holes, hadd _ hmem_hyps, ?_,
    fun χ hχ => validVars_phpHyps n n χ (hmem_hyps χ hχ),
    fun i hi => List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩),
    fun i i' j h1 h2 h3 => List.mem_append_right _
      (List.mem_map.2 ⟨(i, i', j), mem_holeTriples.2 ⟨h1, h2, h3⟩, rfl⟩)⟩
  rw [proofSize_append]
  nlinarith

/-- Descend `d` levels (`d < n`) down Cook's pyramid from level `n` to level `n - d`. -/
private theorem cook_descend_pyramid {n : ℕ} (d : ℕ) (hd : d < n) :
    ∃ L, EF.IsProof (phpHyps n) ⊥ L ∧
      proofSize L ≤ 10 * (n + 1) ^ 3 + d * (150000 * (n + 1) ^ 3) ∧
      (∀ χ ∈ L, ValidVars (VarLevelGe n (n - d)) χ) ∧
      (∀ i, i < n - d + 1 → pigeonFormula n (n - d) i ∈ L) ∧
      (∀ i i' j, i < i' → i' < n - d + 1 → j < n - d →
        holeFormula n (n - d) i i' j ∈ L) := by
  induction d with
  | zero =>
    obtain ⟨L, hL, hsz, hv, hP, hH⟩ := init_top_layer n
    exact ⟨L, hL, by simpa using hsz, by simpa using hv, by simpa using hP, by simpa using hH⟩
  | succ d ih =>
    obtain ⟨L, hL, hsz, hv, hP, hH⟩ := ih (by omega)
    set m := n - (d + 1)
    have hm_lt : m < n := by omega
    have hm_succ : n - d = m + 1 := by omega
    rw [hm_succ] at hv hP hH
    obtain ⟨L', hL', hsz', hv', hP', hH'⟩ := cook_level_step hm_lt hL hv hP hH
    refine ⟨L' ++ L, hL', ?_, hv', hP', hH'⟩
    rw [proofSize_append]
    have hcube : (m + 1) ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hstep : 150000 * (m + 1) ^ 3 ≤ 150000 * (n + 1) ^ 3 := Nat.mul_le_mul_left _ hcube
    nlinarith

/-- Explicit quartic `O((n + 1)⁴)` AST symbol-size upper bound for Cook's Extended Frege refutation
of `PHP^{n+1}_n`. -/
@[expose] def cookSizeBound (n : ℕ) : ℕ :=
  150000 * (n + 1) ^ 4 + 10 * (n + 1) ^ 3 + 100

/-- **Cook's theorem** [Cook and Reckhow][CookReckhow1979]: for every `n`, the pigeonhole formula
`PHP^{n+1}_n` (embedded into `(Fin (n + 1) × Fin n) ⊕ ℕ` to supply fresh extension atoms) has an
Extended Frege refutation of total AST symbol size (`Frege.proofSize`) at most
`cookSizeBound n = O((n + 1)⁴)`. -/
theorem refutableInSize_pigeonhole_succ (n : ℕ) :
    EF.RefutableInSize
      (((CNF.pigeonhole (n + 1) n).relabel
          (Sum.inl : Fin (n + 1) × Fin n → (Fin (n + 1) × Fin n) ⊕ ℕ)).map
        Clause.toFormula)
      (cookSizeBound n) := by
  change EF.RefutableInSize (phpHyps n) (cookSizeBound n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hbot : (⊥ : Formula (CookVar 0)) ∈ phpHyps 0 :=
      pigeonFormula_top_mem_phpHyps (n := 0) (i := 0) (by omega)
    refine (EF.IsProof.nil.hyp hbot).derivableInSize List.mem_cons_self ?_
    simp [cookSizeBound, size_bot]
  · obtain ⟨L, hL, hsz, hv, hP, hH⟩ := cook_descend_pyramid (n := n) (n - 1) (by omega)
    have h1 : n - (n - 1) = 1 := by omega
    rw [h1] at hv hP hH
    set Δ : List (Formula (CookVar n)) :=
      [pigeonFormula n 1 0, pigeonFormula n 1 1, holeFormula n 1 0 1 0]
    have hΔ : ∀ δ ∈ Δ, δ ∈ L := by
      intro δ hδ
      simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl
      · exact hP 0 (by omega)
      · exact hP 1 (by omega)
      · exact hH 0 1 0 (by omega) (by omega) (by omega)
    have hbot_der : DerivesInOn (VarLevelGe n 1) (phpHyps n ++ Δ) ⊥ 100 :=
      dBaseOne (P := VarLevelGe n 1) (v₀ := cookVar n 1 0 0) (v₁ := cookVar n 1 1 0)
        (varLevelGe_cookVar le_rfl) (varLevelGe_cookVar le_rfl)
        (List.mem_append_right _ (by simp [Δ, pigeonFormula, pigeonAntecedents]))
        (List.mem_append_right _ (by simp [Δ, pigeonFormula, pigeonAntecedents]))
        (List.mem_append_right _ (by simp [Δ, holeFormula]))
    obtain ⟨M', hM', hsM', hbotM', -⟩ := ef_cut_on hL hv hΔ hbot_der
    refine hM'.derivableInSize hbotM' ?_
    rw [proofSize_append, cookSizeBound]
    have hnd : (n - 1) * (150000 * (n + 1) ^ 3) ≤ 150000 * (n + 1) ^ 4 :=
      calc (n - 1) * (150000 * (n + 1) ^ 3)
          ≤ (n + 1) * (150000 * (n + 1) ^ 3) := Nat.mul_le_mul_right _ (by omega)
        _ = 150000 * (n + 1) ^ 4 := by ring
    omega

/-- **Extended Frege has polynomially bounded AST symbol-size refutations of `PHP^{n+1}_n`**
[Cook and Reckhow][CookReckhow1979]. -/
theorem exists_polynomiallyBounded_refutableInSize_pigeonhole :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      ∀ n, EF.RefutableInSize
        (((CNF.pigeonhole (n + 1) n).relabel
            (Sum.inl : Fin (n + 1) × Fin n → (Fin (n + 1) × Fin n) ⊕ ℕ)).map
          Clause.toFormula)
        (p n) :=
  ⟨cookSizeBound, by unfold cookSizeBound; fun_prop, refutableInSize_pigeonhole_succ⟩

/-! ### Unconditional exponential separation of Extended Frege over Resolution -/

/-- **Exponential separation of Extended Frege from Resolution on `PHP^{n+1}_n`**
[Cook and Reckhow][CookReckhow1979] [Haken][Haken1985]: if every Extended Frege refutation of
`(CNF.pigeonhole (n + 1) n).relabel Sum.inl` of total AST symbol size at most `s` yields a
resolution refutation of the same formula with at most `f s` lines, then
`2 ^ (n / 24) ≤ f (cookSizeBound n)`. -/
theorem two_pow_le_of_forall_refutableInSize_pigeonhole {f : ℕ → ℕ} {n : ℕ}
    (hf : ∀ s, EF.RefutableInSize
        (((CNF.pigeonhole (n + 1) n).relabel
            (Sum.inl : Fin (n + 1) × Fin n → (Fin (n + 1) × Fin n) ⊕ ℕ)).map
          Clause.toFormula) s →
      ((CNF.pigeonhole (n + 1) n).relabel
          (Sum.inl : Fin (n + 1) × Fin n → (Fin (n + 1) × Fin n) ⊕ ℕ)).RefutableInSize (f s)) :
    2 ^ (n / 24) ≤ f (cookSizeBound n) :=
  CNF.two_pow_le_of_refutableInSize_pigeonhole
    ((hf _ (refutableInSize_pigeonhole_succ n)).of_relabel Sum.inl_injective)

/-- **Resolution does not polynomially simulate Extended Frege** [Cook and Reckhow][CookReckhow1979]
[Haken][Haken1985]: no polynomially bounded function `f` converts every Extended Frege refutation
of `(CNF.pigeonhole (n + 1) n).relabel Sum.inl` (measured in total AST symbol size) into a
resolution refutation of the same formula (measured in line count). -/
theorem not_exists_polynomiallyBounded_resolution_simulates_pigeonhole :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      EF.RefutableInSize
        (((CNF.pigeonhole (n + 1) n).relabel
            (Sum.inl : Fin (n + 1) × Fin n → (Fin (n + 1) × Fin n) ⊕ ℕ)).map
          Clause.toFormula) s →
      ((CNF.pigeonhole (n + 1) n).relabel
          (Sum.inl : Fin (n + 1) × Fin n → (Fin (n + 1) × Fin n) ⊕ ℕ)).RefutableInSize (f s) := by
  rintro ⟨f, hf, hsim⟩
  have hcook : PolynomiallyBounded cookSizeBound := by unfold cookSizeBound; fun_prop
  have hg : PolynomiallyBounded fun k => f (cookSizeBound (24 * k)) :=
    hf.comp (hcook.comp (by fun_prop))
  obtain ⟨k, hk⟩ := hg.eventually_lt_two_pow.exists
  have hlb := two_pow_le_of_forall_refutableInSize_pigeonhole (hsim (24 * k))
  rw [show 24 * k / 24 = k by omega] at hlb
  exact absurd hk (not_lt.2 hlb)

end CookPyramid

end Cslib.Logic.PL.EF
