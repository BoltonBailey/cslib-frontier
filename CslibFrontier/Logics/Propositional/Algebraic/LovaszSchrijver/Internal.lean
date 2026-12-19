/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Internal Degree-2 Evaluation, `DerivableInSize`, and Lift-and-Project Invariant Substrate

Privately imported implementation helpers shared across `LovaszSchrijver.DynamicPsatz`,
`LovaszSchrijver.HalfCube`, and `LovaszSchrijver.Pigeonhole`: affine degree-`≤ 1` decomposition,
`LS.DerivableInSize` combinators, the degree-`2` linear functional `evalDegTwo`, conditioning
identities, and the unified state-indexed `LS.InRound` nonnegativity induction
(`inRound_evalDegTwo_nonneg`).
-/

public section

open MvPolynomial Finset

namespace Cslib.Logic.PL.LS.Internal

/-- Every multivariate polynomial of total degree at most `1` decomposes as
`C (p.coeff 0) + ∑ i, C (p.coeff (Finsupp.single i 1)) * X i`. -/
theorem eq_C_add_sum_C_mul_X_of_totalDegree_le_one {σ R : Type*} [Fintype σ]
    [CommSemiring R] {p : MvPolynomial σ R} (hp : p.totalDegree ≤ 1) :
    p = C (p.coeff 0) + ∑ i : σ, C (p.coeff (Finsupp.single i 1)) * X i := by
  have hmap := MvPolynomial.eval_eq_affine_of_totalDegree_le_one
    (F := p.map (C : R →+* MvPolynomial σ R)) ((totalDegree_map_le _ _).trans hp) X
  simpa [eval_map, eval₂_eta, coeff_map] using hmap

/-- Every polynomial in `SOS.Psatz.cnfIneqs φ` has total degree at most `1`. -/
theorem cnfIneqs_totalDegree_le_one {V R : Type*} [DecidableEq V] [CommRing R] (φ : CNF V) :
    ∀ p ∈ (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial V R)), p.totalDegree ≤ 1 :=
  SOS.Psatz.forall_mem_cnfIneqs_iff.2
    ⟨fun c _ => Ineq.totalDegree_toPoly_le c.toIneq, totalDegree_X_le, totalDegree_one_sub_X_le⟩

section DerivableComb

variable {k : LS.Variant} {V R : Type*} [CommRing R] [LinearOrder R]
  {Γ : Set (MvPolynomial V R)}

/-- Weakening the size bound of `LS.DerivableInSize`. -/
theorem derivableInSize_mono {p : MvPolynomial V R} {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂)
    (h : LS.DerivableInSize k Γ p s₁) : LS.DerivableInSize k Γ p s₂ :=
  let ⟨ls, hls, hm, hlen⟩ := h
  ⟨ls, hls, hm, hlen.trans hle⟩

/-- A hypothesis `p ∈ Γ` is derivable in `1` line. -/
theorem derivableInSize_hyp {p : MvPolynomial V R} (hp : p ∈ Γ) :
    LS.DerivableInSize k Γ p 1 :=
  ⟨[p], LineProof.nil.hyp hp, List.mem_cons_self, le_rfl⟩

/-- Any nullary `LS.Rule` derives its conclusion in `1` line. -/
theorem derivableInSize_rule_nil {p : MvPolynomial V R} (hr : LS.Rule k V R ⟨[], p⟩) :
    LS.DerivableInSize k Γ p 1 :=
  ⟨[p], LineProof.step (R := LS.rules k V R) LineProof.nil hr (by simp), List.mem_cons_self, le_rfl⟩

/-- Any unary `LS.Rule` increases derivation size by `1`. -/
theorem derivableInSize_rule_unary {p q : MvPolynomial V R} {s : ℕ}
    (hr : LS.Rule k V R ⟨[p], q⟩) (hp : LS.DerivableInSize k Γ p s) :
    LS.DerivableInSize k Γ q (s + 1) :=
  let ⟨ls, hls, hm, hlen⟩ := hp
  ⟨q :: ls, LineProof.step (R := LS.rules k V R) hls hr (by simp [hm]),
    List.mem_cons_self, Nat.succ_le_succ hlen⟩

/-- `0` is derivable in `1` line. -/
theorem derivableInSize_zero : LS.DerivableInSize k Γ (0 : MvPolynomial V R) 1 := by
  simpa using derivableInSize_rule_nil (k := k) (Γ := Γ) (LS.Rule.const (R := R) le_rfl)

/-- Adding two derivable lines costs `s₁ + s₂ + 1` lines. -/
theorem derivableInSize_add {p q : MvPolynomial V R} {s₁ s₂ : ℕ}
    (hp : LS.DerivableInSize k Γ p s₁) (hq : LS.DerivableInSize k Γ q s₂) :
    LS.DerivableInSize k Γ (p + q) (s₁ + s₂ + 1) := by
  obtain ⟨ls₁, h₁, hm₁, hlen₁⟩ := hp
  obtain ⟨ls₂, h₂, hm₂, hlen₂⟩ := hq
  refine ⟨(p + q) :: (ls₁ ++ ls₂),
    LineProof.step (h₁.append h₂) (LS.Rule.add p q) (by simp [hm₁, hm₂]),
    List.mem_cons_self, ?_⟩
  simp only [List.length_cons, List.length_append]
  omega

private theorem derivableInSize_list_sum {B : ℕ} :
    ∀ xs : List (MvPolynomial V R), (∀ p ∈ xs, LS.DerivableInSize k Γ p B) →
      LS.DerivableInSize k Γ xs.sum ((B + 1) * xs.length + 1)
  | [], _ => derivableInSize_zero
  | p :: xs, hxs => by
    have hp := hxs p List.mem_cons_self
    have hrest := derivableInSize_list_sum xs fun q hq => hxs q (List.mem_cons_of_mem _ hq)
    refine derivableInSize_mono ?_ (derivableInSize_add hp hrest)
    simp only [List.length_cons]
    nlinarith

/-- Summing `f` over a finset `s` whose terms each have size-`≤ B` derivations costs
`(B + 1) * #s + 1`. -/
theorem derivableInSize_sum {ι : Type*} {B : ℕ} (s : Finset ι) (f : ι → MvPolynomial V R)
    (hf : ∀ i ∈ s, LS.DerivableInSize k Γ (f i) B) :
    LS.DerivableInSize k Γ (∑ i ∈ s, f i) ((B + 1) * #s + 1) := by
  have h := derivableInSize_list_sum (k := k) (Γ := Γ) (B := B) (s.toList.map f) fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    exact hf i (Finset.mem_toList.1 hi)
  simpa using h

end DerivableComb

section DegTwoEval

variable {V R : Type*} [CommRing R]

private theorem single_add_single_eq_iff {a b c d : V}
    (h : Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single c 1 + Finsupp.single d 1) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have ha := congrArg (fun f : V →₀ ℕ => f a) h
  simp only [add_apply, Finsupp.single_eq_same] at ha
  have hmem : c = a ∨ d = a := by_contra fun hnot => by
    push Not at hnot
    rw [Finsupp.single_eq_of_ne hnot.1.symm, Finsupp.single_eq_of_ne hnot.2.symm] at ha
    omega
  rcases hmem with rfl | rfl
  · exact Or.inl ⟨rfl, Finsupp.single_left_injective one_ne_zero (add_left_cancel h)⟩
  · exact Or.inr ⟨rfl, Finsupp.single_left_injective one_ne_zero
      (add_left_cancel (add_comm (Finsupp.single c 1) _ ▸ h))⟩

private noncomputable def pairMono (s : Sym2 V) : V →₀ ℕ :=
  s.lift ⟨fun a b => Finsupp.single a 1 + Finsupp.single b 1, fun _ _ => add_comm _ _⟩

private theorem pairMono_injective : Function.Injective (pairMono (V := V)) := by
  intro s₁ s₂ h
  induction s₁ using Sym2.ind with | _ a b =>
  induction s₂ using Sym2.ind with | _ c d =>
  rcases single_add_single_eq_iff h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

private noncomputable def monoVal (y : V → R) {Y : V → V → R} (hY : ∀ u v, Y u v = Y v u) :
    (V →₀ ℕ) → R :=
  Function.extend (fun _ : Unit => (0 : V →₀ ℕ)) (fun _ => 1) <|
    Function.extend (fun a : V => Finsupp.single a 1) y <|
      Function.extend pairMono (Sym2.lift ⟨Y, hY⟩) 0

/-- Linear functional sending `1 ↦ 1`, `X v ↦ y v`, and `X u * X v ↦ Y u v` (for symmetric `Y`),
vanishing on monomials of degree `≥ 3`. -/
noncomputable def evalDegTwo (y : V → R) {Y : V → V → R} (hY : ∀ u v, Y u v = Y v u) :
    MvPolynomial V R →ₗ[R] R :=
  (Finsupp.linearCombination R (monoVal y hY)).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

private theorem evalDegTwo_monomial (y : V → R) {Y : V → V → R} (hY : ∀ u v, Y u v = Y v u)
    (m : V →₀ ℕ) (c : R) :
    evalDegTwo y hY (monomial m c) = c * monoVal y hY m := by
  simp [evalDegTwo, monomial, AddMonoidAlgebra.coeffLinearEquiv_apply,
    Finsupp.linearCombination_single]

/-- `evalDegTwo` sends constant polynomials `C c` to `c`. -/
@[simp] theorem evalDegTwo_C (y : V → R) {Y : V → V → R} (hY : ∀ u v, Y u v = Y v u) (c : R) :
    evalDegTwo y hY (C c) = c := by
  rw [C_apply, evalDegTwo_monomial, monoVal,
    Function.Injective.extend_apply (fun _ _ _ => rfl) _ _ (), mul_one]

/-- `evalDegTwo` sends `1` to `1`. -/
@[simp] theorem evalDegTwo_one (y : V → R) {Y : V → V → R} (hY : ∀ u v, Y u v = Y v u) :
    evalDegTwo y hY (1 : MvPolynomial V R) = 1 := by
  rw [← map_one C, evalDegTwo_C]

/-- `evalDegTwo` is homogeneous under multiplication by constant polynomials `C c`. -/
@[simp] theorem evalDegTwo_C_mul (y : V → R) {Y : V → V → R} (hY : ∀ u v, Y u v = Y v u)
    (c : R) (p : MvPolynomial V R) :
    evalDegTwo y hY (C c * p) = c * evalDegTwo y hY p := by
  rw [← smul_eq_C_mul, (evalDegTwo y hY).map_smul, smul_eq_mul]

/-- `evalDegTwo` evaluates a single variable `X v` at `y v`. -/
@[simp] theorem evalDegTwo_X (y : V → R) {Y : V → V → R} (hY : ∀ u v, Y u v = Y v u) (v : V) :
    evalDegTwo y hY (X v) = y v := by
  rw [X, evalDegTwo_monomial, monoVal, Function.extend_apply' _ _ _ (by simp [eq_comm]),
    (Finsupp.single_left_injective one_ne_zero).extend_apply, one_mul]

/-- For symmetric `Y`, `evalDegTwo` evaluates `X u * X v` at `Y u v`. -/
theorem evalDegTwo_X_mul_X (y : V → R) {Y : V → V → R} (hY : ∀ u v, Y u v = Y v u) (u v : V) :
    evalDegTwo y hY (X u * X v) = Y u v := by
  have hsum : (Finsupp.single u 1 + Finsupp.single v 1 : V →₀ ℕ).sum (fun _ e => e) = 2 := by
    simp [Finsupp.sum_add_index']
  rw [X, X, monomial_mul_monomial, one_mul, evalDegTwo_monomial, one_mul, monoVal,
    Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => by simp [← h] at hsum),
    Function.extend_apply' _ _ _ (fun ⟨c, h⟩ => by simp [← h] at hsum)]
  exact pairMono_injective.extend_apply (Sym2.lift ⟨Y, hY⟩) 0 s(u, v)

/-- For symmetric `Y` with diagonal `Y v v = y v`, `evalDegTwo` annihilates `X v ^ 2 - X v`. -/
theorem evalDegTwo_X_sq_sub_X (y : V → R) {Y : V → V → R} (hY : ∀ u v, Y u v = Y v u)
    (hdiag : ∀ v, Y v v = y v) (v : V) :
    evalDegTwo y hY (X v ^ 2 - X v) = 0 := by
  rw [pow_two, map_sub, evalDegTwo_X_mul_X, evalDegTwo_X, hdiag, sub_self]

private theorem evalDegTwo_mul_affine_eq_sum [Finite V] {ι : Type*} (s : Finset ι) (w : ι → R)
    (y : V → R) {Y : V → V → R} (hY : ∀ u v, Y u v = Y v u) (y' : ι → V → R)
    (f : MvPolynomial V R)
    (h0 : evalDegTwo y hY f = ∑ k ∈ s, w k)
    (ha : ∀ v, evalDegTwo y hY (f * X v) = ∑ k ∈ s, w k * y' k v)
    {q : MvPolynomial V R} (hq : q.totalDegree ≤ 1) :
    evalDegTwo y hY (f * q) = ∑ k ∈ s, w k * eval (y' k) q := by
  cases nonempty_fintype V
  conv_lhs => rw [eq_C_add_sum_C_mul_X_of_totalDegree_le_one hq, mul_add, Finset.mul_sum]
  simp only [map_add, map_sum, mul_left_comm f (C _), evalDegTwo_C_mul, mul_comm f (C _), h0, ha,
    MvPolynomial.eval_eq_affine_of_totalDegree_le_one hq, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- On affine (`totalDegree ≤ 1`) polynomials over a finite variable set, `evalDegTwo y hY` agrees
with ordinary evaluation `eval y`. -/
theorem evalDegTwo_eq_eval_of_totalDegree_le_one [Finite V]
    (y : V → R) {Y : V → V → R} (hY : ∀ u v, Y u v = Y v u)
    {p : MvPolynomial V R} (hp : p.totalDegree ≤ 1) :
    evalDegTwo y hY p = eval y p := by
  simpa using evalDegTwo_mul_affine_eq_sum ({()} : Finset Unit) (fun _ => (1 : R)) y hY
    (fun _ => y) 1 (by simp) (fun v => by simp) hp

/-- Conditioning identity for `X u * q`: if row `u` of `Y` scales `y'` by `c = y u`, then
`evalDegTwo y hY (X u * q) = c * eval y' q` for every affine `q`. -/
theorem evalDegTwo_X_mul_eq_mul_eval [Finite V] (y y' : V → R) {Y : V → V → R}
    (hY : ∀ u v, Y u v = Y v u) (u : V) {c : R} (hc : y u = c)
    (hrow : ∀ v, Y u v = c * y' v) {q : MvPolynomial V R} (hq : q.totalDegree ≤ 1) :
    evalDegTwo y hY (X u * q) = c * eval y' q := by
  simpa using evalDegTwo_mul_affine_eq_sum ({()} : Finset Unit) (fun _ => c) y hY (fun _ => y')
    (X u) (by simpa using hc) (fun v => by simpa [evalDegTwo_X_mul_X] using hrow v) hq

/-- Sum-of-extensions conditioning identity for `c * evalDegTwo y hY ((1 - X u) * q)` when
`c * (1 - y u) = ∑ k ∈ s, w k` and `c * (y v - Y u v) = ∑ k ∈ s, w k * y' k v`. -/
theorem evalDegTwo_mul_one_sub_X_mul_eq_sum_eval [Finite V] {ι : Type*} (s : Finset ι)
    (w : ι → R) (y : V → R) (y' : ι → V → R) {Y : V → V → R} (hY : ∀ u v, Y u v = Y v u) (u : V)
    {c : R} (hc : c * (1 - y u) = ∑ k ∈ s, w k)
    (hrow : ∀ v, c * (y v - Y u v) = ∑ k ∈ s, w k * y' k v)
    {q : MvPolynomial V R} (hq : q.totalDegree ≤ 1) :
    c * evalDegTwo y hY ((1 - X u) * q) = ∑ k ∈ s, w k * eval (y' k) q := by
  rw [← evalDegTwo_C_mul, ← mul_assoc]
  refine evalDegTwo_mul_affine_eq_sum s w y hY y' (C c * (1 - X u)) (by simpa using hc) ?_ hq
  intro v
  rw [mul_assoc, sub_mul, one_mul, evalDegTwo_C_mul, map_sub, evalDegTwo_X, evalDegTwo_X_mul_X]
  exact hrow v

/-- Conditioning identity for `(1 - X u) * q`: if `y - Y u` scales `y'` by `c = 1 - y u`, then
`evalDegTwo y hY ((1 - X u) * q) = c * eval y' q` for every affine `q`. -/
theorem evalDegTwo_one_sub_X_mul_eq_mul_eval [Finite V] (y y' : V → R) {Y : V → V → R}
    (hY : ∀ u v, Y u v = Y v u) (u : V) {c : R} (hc : 1 - y u = c)
    (hrow : ∀ v, y v - Y u v = c * y' v) {q : MvPolynomial V R} (hq : q.totalDegree ≤ 1) :
    evalDegTwo y hY ((1 - X u) * q) = c * eval y' q := by
  simpa using evalDegTwo_mul_one_sub_X_mul_eq_sum_eval ({()} : Finset Unit) (fun _ => c)
    y (fun _ => y') hY u (c := 1) (by simpa using hc) (fun v => by simpa using hrow v) hq

/-- Unified state-indexed `LS.InRound` nonnegativity invariant for degree-2 linear functionals
`evalDegTwo (y s) (hY s)` on affine hypothesis sets `Γ`. -/
theorem inRound_evalDegTwo_nonneg [Finite V] [LinearOrder R] [IsStrictOrderedRing R]
    {S : Type*} {k : LS.Variant} {Γ : Set (MvPolynomial V R)}
    (P : ℕ → S → Prop) (y : S → V → R) {Y : S → V → V → R}
    (hY : ∀ s u v, Y s u v = Y s v u)
    (h0 : ∀ s v, 0 ≤ y s v) (h1 : ∀ s v, y s v ≤ 1) (hdiag : ∀ s v, Y s v v = y s v)
    (hΓdeg : ∀ p ∈ Γ, p.totalDegree ≤ 1) (hlift : ∀ {r s}, P (r + 1) s → P r s)
    (hhyp : ∀ {s p}, P 0 s → p ∈ Γ → 0 ≤ eval (y s) p)
    (hsq : k.hasSq = true → ∀ s (p : MvPolynomial V R), p.totalDegree ≤ 1 →
      0 ≤ evalDegTwo (y s) (hY s) (p ^ 2))
    (hmulX : ∀ {r s} (v : V) {q : MvPolynomial V R}, q.totalDegree ≤ 1 → P (r + 1) s →
      (∀ s', P r s' → 0 ≤ eval (y s') q) → 0 ≤ evalDegTwo (y s) (hY s) (X v * q))
    (hmulOneSubX : ∀ {r s} (v : V) {q : MvPolynomial V R}, q.totalDegree ≤ 1 → P (r + 1) s →
      (∀ s', P r s' → 0 ≤ eval (y s') q) → 0 ≤ evalDegTwo (y s) (hY s) ((1 - X v) * q)) :
    ∀ {r : ℕ} {p : MvPolynomial V R}, LS.InRound k Γ r p →
      ∀ s, P r s → 0 ≤ evalDegTwo (y s) (hY s) p := by
  intro r p h
  induction h with
  | hyp hp =>
    intro s hs
    rw [evalDegTwo_eq_eval_of_totalDegree_le_one _ _ (hΓdeg _ hp)]
    exact hhyp hs hp
  | nonneg v => exact fun s _ => by simpa using h0 s v
  | leOne v => exact fun s _ => by simpa [sub_nonneg] using h1 s v
  | const hc => exact fun _ _ => by simpa using hc
  | boolPos _ v => exact fun s _ => by rw [evalDegTwo_X_sq_sub_X (y s) (hY s) (hdiag s)]
  | boolNeg _ v =>
    intro s _
    rw [show X v - X v ^ 2 = -(X v ^ 2 - X v : MvPolynomial V R) by ring, map_neg,
      evalDegTwo_X_sq_sub_X (y s) (hY s) (hdiag s), neg_zero]
  | sq hk q hc hq => exact fun s _ => by simpa using mul_nonneg hc (hsq hk s q hq)
  | lift _ ih => exact fun s hs => ih s (hlift hs)
  | add _ _ ih1 ih2 => exact fun s hs => by simpa using add_nonneg (ih1 s hs) (ih2 s hs)
  | smul hc _ ih => exact fun s hs => by simpa using mul_nonneg hc (ih s hs)
  | mulX v hq _ ih =>
    exact fun s hs => hmulX v hq hs fun s' hs' =>
      evalDegTwo_eq_eval_of_totalDegree_le_one (y s') (hY s') hq ▸ ih s' hs'
  | mulOneSubX v hq _ ih =>
    exact fun s hs => hmulOneSubX v hq hs fun s' hs' =>
      evalDegTwo_eq_eval_of_totalDegree_le_one (y s') (hY s') hq ▸ ih s' hs'

/-- Rank lower bound corollary of `inRound_evalDegTwo_nonneg`: if a valid state `s` satisfies
`P r s`, then `-1` cannot be derived in round `r`. -/
theorem not_inRound_neg_one_of_evalDegTwo [LinearOrder R] [IsStrictOrderedRing R]
    {S : Type*} {k : LS.Variant} {Γ : Set (MvPolynomial V R)} {r : ℕ}
    {P : ℕ → S → Prop} {y : S → V → R} {Y : S → V → V → R} {hY : ∀ s u v, Y s u v = Y s v u}
    (hinv : ∀ {p : MvPolynomial V R}, LS.InRound k Γ r p →
      ∀ s, P r s → 0 ≤ evalDegTwo (y s) (hY s) p)
    {s : S} (hs : P r s) : ¬ LS.InRound k Γ r (-1) := fun h => by
  linarith [zero_lt_one (α := R), show (0 : R) ≤ -1 by simpa using hinv h s hs]

end DegTwoEval

end Cslib.Logic.PL.LS.Internal
