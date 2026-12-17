/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CountingPrinciple
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.CuttingPlanes.ChvatalRank
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Image
import CslibFrontier.Logics.Propositional.CuttingPlanes.Pigeonhole
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Zero-`Real` Chvátal–Gomory Rank Completeness, Exact `K_n` Clique Rank, and Edmonds Blossom

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
characterization of Chvátal–Gomory closure depth over `{0, 1}^V`:

1. **Bockmayr–Eisenbrand–Hartmann–Schulz `|V|`-Round Completeness**
   ([BockmayrEisenbrandHartmannSchulz1999]): every unsatisfiable
   system over `V` (with arbitrary unbounded integer weights) derives `Ineq.contra` in round `|V|`
   (matching `halfCubeCornerSys n`), and every entailed clause `c` lies in round
   `min |V| (|V| + 1 - c.width)`.
2. **Chvátal Exact `K_n` Clique Rank, `PHP^m_n` Rank & Edmonds Blossom** ([Edmonds][Edmonds1965];
   [Chvátal][Chvatal1973]): exact `n ≤ 2 ^ r + 1` (`Nat.clog 2 (n - 1)`) rank of
   `cliqueIneq n`, `PHP^m_n` rank pincer, exact rank `1` of `blossomIneq k` on `K_{2k+1}`, and a
   `16 (k + 1) ^ 3`-line Cutting Planes refutation of `CNF.countTwo (2 * k + 1)`.

## Main definitions

* `Cslib.Logic.PL.CuttingPlanes.forbidIneq`: unit-coefficient clause inequality forbidding
  assignments agreeing with `a` on `S`.
* `Cslib.Logic.PL.CuttingPlanes.edgeCliqueSys`: pairwise edge-packing inequalities `-xᵢ - xⱼ ≥ -1`
  (`i ≠ j`) of `K_n`.
* `Cslib.Logic.PL.CuttingPlanes.cliqueIneq`: full clique inequality `∑ᵢ (-xᵢ) ≥ -1` on `K_n`.
* `Cslib.Logic.PL.CuttingPlanes.degreeOneMatchingSys`: matching degree constraints
  `∑_{e ∋ u} (-xₑ) ≥ -1` on `K_m`.
* `Cslib.Logic.PL.CuttingPlanes.blossomIneq`: Edmonds' odd-clique blossom inequality
  `∑_{e ∈ E(K_{2k+1})} (-xₑ) ≥ -k`.

## Main results

* `Cslib.Logic.PL.CuttingPlanes.InCGRound.contra_of_unsat`: Bockmayr–Eisenbrand–Hartmann–Schulz
  `|V|`-round Chvátal–Gomory refutation completeness over `{0, 1}^V`.
* `Cslib.Logic.PL.CuttingPlanes.extremal_unsat_cgRank_eq`: exact worst-case Chvátal–Gomory
  refutation rank `n` on `{0, 1}^n`, matched by `halfCubeCornerSys n`.
* `Cslib.Logic.PL.CuttingPlanes.InCGRound.clause_of_forall_holds`: sharp Chvátal–Gomory rank
  `min |V| (|V| + 1 - c.width)` for every semantically entailed clause `c`.
* `Cslib.Logic.PL.CuttingPlanes.InCGRound.relabel`: functoriality of `InCGRound` under arbitrary
  variable relabelling `f : V → W`.
* `Cslib.Logic.PL.CuttingPlanes.inCGRound_cliqueIneq_iff`: Chvátal's exact `K_n` clique rank
  characterization `InCGRound (edgeCliqueSys n) r (cliqueIneq n) ↔ n ≤ 2 ^ r + 1`.
* `Cslib.Logic.PL.CuttingPlanes.inCGRound_cliqueIneq_clog`: exact `Nat.clog 2 (n - 1)` rank of
  `cliqueIneq n` over `edgeCliqueSys n`.
* `Cslib.Logic.PL.CuttingPlanes.inCGRound_pigeonhole_pincer`: logarithmic `Nat.clog 2 (m - 1)`
  refutation rank upper bound and round-`0` impossibility (`2 ≤ n`) for `CNF.pigeonhole m n`.
* `Cslib.Logic.PL.CuttingPlanes.edmonds_blossom_cgRank_exact_one`: exact rank `1` of
  `blossomIneq k` over `degreeOneMatchingSys (2 * k + 1)` (`k ≥ 1`).
* `Cslib.Logic.PL.CuttingPlanes.refutableInSize_and_cgRank_countTwo`: `16 (k + 1) ^ 3`-line
  Cutting Planes refutation and `Nat.clog 2 (2 * k - 1) + 1` Chvátal–Gomory rank bound for
  `CNF.countTwo (2 * k + 1)`.

## References

* [M. Ajtai, *Parity and the Pigeonhole Principle*][Ajtai1990]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
* [A. Bockmayr, F. Eisenbrand, M. E. Hartmann, A. S. Schulz, *On the Chvátal Rank of Polytopes in
  the 0/1 Cube*][BockmayrEisenbrandHartmannSchulz1999]
* [V. Chvátal, *Edmonds polytopes and a hierarchy of combinatorial problems*][Chvatal1973]
* [V. Chvátal, W. Cook, and M. Hartmann, *On cutting-plane proofs in combinatorial
  optimization*][ChvatalCookHartmann1989]
* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL.CuttingPlanes

open Finset
open scoped BigOperators

/-! ### Auxiliary `Ineq` and `InCGRound` Helpers -/

private theorem sum_coeff_pair {V : Type*} [Fintype V] (a b : V) :
    (∑ x : V, (Ineq.contra + (Ineq.leOne a + Ineq.leOne b)).coeff x) = -2 := by
  classical
  simp only [Ineq.coeff_add, Ineq.coeff_contra, Ineq.coeff_leOne, zero_add, add_apply,
    Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  norm_num

private theorem InCGRound.trans {V : Type*} {Γ Δ : Set (Ineq V)} {r₁ r₂ : ℕ} {I : Ineq V}
    (hΔ : ∀ J ∈ Δ, InCGRound Γ r₁ J) (h : InCGRound Δ r₂ I) :
    InCGRound Γ (r₁ + r₂) I := by
  induction h with
  | hyp hJ => exact hΔ _ hJ
  | nonneg v => exact (InCGRound.nonneg v).mono_round (Nat.zero_le r₁)
  | leOne v => exact (InCGRound.leOne v).mono_round (Nat.zero_le r₁)
  | zero => exact InCGRound.zero.mono_round (Nat.zero_le r₁)
  | lift _ ih => exact ih.lift
  | weaken b hb _ ih => exact ih.weaken b hb
  | smul c _ ih => exact ih.smul c
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | div c hc hdvd _ ih => exact ih.div c hc hdvd

private theorem InCGRound.mono_set {V : Type*} {Γ Δ : Set (Ineq V)} {r : ℕ} {I : Ineq V}
    (hsub : Γ ⊆ Δ) (h : InCGRound Γ r I) : InCGRound Δ r I := by
  simpa only [Nat.zero_add] using InCGRound.trans (fun _ hJ => .hyp (hsub hJ)) h

private theorem InCGRound.sum {V ι : Type*} {Γ : Set (Ineq V)} {r : ℕ} (s : Finset ι)
    (f : ι → Ineq V) (hf : ∀ i ∈ s, InCGRound Γ r (f i)) :
    InCGRound Γ r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using InCGRound.zero.mono_round (Nat.zero_le r)
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private theorem inCGRound_zero_mul_bound_le_sum {V : Type*} [Fintype V] {Γ : Set (Ineq V)}
    {D : ℤ} (hD : 1 ≤ D) (hΓ : ∀ E ∈ Γ, D * E.bound ≤ ∑ v : V, E.coeff v)
    {I : Ineq V} (hI : InCGRound Γ 0 I) :
    D * I.bound ≤ ∑ v : V, I.coeff v := by
  classical
  have haux : ∀ {r : ℕ} {J : Ineq V}, InCGRound Γ r J → r = 0 →
      D * J.bound ≤ ∑ v : V, J.coeff v := by
    intro r J hd
    induction hd with
    | hyp hE => intro _; exact hΓ _ hE
    | nonneg v =>
      intro _
      simp only [Ineq.bound_nonneg, mul_zero, Ineq.coeff_nonneg, Finsupp.single_apply,
        Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      omega
    | leOne v =>
      intro _
      simp only [Ineq.bound_leOne, mul_neg, mul_one, Ineq.coeff_leOne, Finsupp.single_apply,
        Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      omega
    | zero => intro _; simp
    | lift _ => intro hr; cases hr
    | weaken b hb _ ih =>
      intro hr
      exact (mul_le_mul_of_nonneg_left hb (by omega)).trans (ih hr)
    | smul c _ ih =>
      intro hr
      have h1 := ih hr
      simp only [Ineq.bound_nsmul, Ineq.coeff_nsmul, smul_apply, nsmul_eq_mul,
        ← Finset.mul_sum]
      nlinarith
    | add _ _ ih1 ih2 =>
      intro hr
      have h1 := ih1 hr
      have h2 := ih2 hr
      simp only [Ineq.bound_add, Ineq.coeff_add, add_apply, Finset.sum_add_distrib]
      linarith
    | div _ _ _ _ => intro hr; cases hr
  exact haux hI rfl

private theorem DerivableInSize.mono_set {V : Type*} {Γ Δ : Set (Ineq V)} {I : Ineq V} {s : ℕ}
    (hsub : Γ ⊆ Δ) (h : DerivableInSize Γ I s) : DerivableInSize Δ I s :=
  let ⟨ls, hls, hI, hlen⟩ := h
  ⟨ls, hls.mono hsub, hI, hlen⟩

/-! ### 1. Sharp Universal Chvátal–Gomory Rank Completeness on `{0, 1}^V` -/

/-- Unit-coefficient clause inequality forbidding assignments agreeing with `a` on `S`. -/
@[expose] noncomputable def forbidIneq {V : Type*} (S : Finset V) (a : V → Bool) : Ineq V where
  coeff := ∑ v ∈ S, Finsupp.single v (if a v then (-1 : ℤ) else 1)
  bound := 1 - ((S.filter fun v => a v = true).card : ℤ)

private theorem forbidIneq_eq {V : Type*} (S : Finset V) (a : V → Bool) :
    forbidIneq S a = Ineq.contra + ∑ v ∈ S, if a v then Ineq.leOne v else Ineq.nonneg v := by
  refine Ineq.ext ?_ ?_
  · simp only [forbidIneq, Ineq.coeff_add, Ineq.coeff_contra, zero_add, Ineq.coeff_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases a v <;> simp
  · simp only [forbidIneq, Ineq.bound_add, Ineq.bound_contra, Ineq.bound_sum, Finset.card_filter,
      Nat.cast_sum]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    cases a v <;> simp

private theorem forbidIneq_lhs_self {V : Type*} (S : Finset V) (a : V → Bool) :
    (forbidIneq S a).lhs a = (forbidIneq S a).bound - 1 := by
  rw [forbidIneq_eq]
  have hlit : ∀ v : V,
      (if a v then Ineq.leOne v else Ineq.nonneg v).lhs a =
        (if a v then Ineq.leOne v else Ineq.nonneg v).bound := fun v => by
    cases h : a v <;> simp [h]
  simp only [Ineq.lhs_add, Ineq.lhs_sum, Ineq.bound_add, Ineq.bound_contra, Ineq.bound_sum,
    Ineq.lhs_contra, hlit]
  omega

private theorem inCGRound_one_forbidIneq_univ {V : Type*} [Fintype V] {Γ : Set (Ineq V)}
    {a : V → Bool} (hfail : ∃ E ∈ Γ, ¬ E.Holds a) :
    InCGRound Γ 1 (forbidIneq univ a) := by
  classical
  obtain ⟨E, hE, hEa⟩ := hfail
  have hd : 1 ≤ E.bound - E.lhs a := by
    rw [Ineq.Holds, not_le] at hEa
    omega
  let A : ℤ := ∑ v : V, |E.coeff v|
  let M : ℕ := (A + (E.bound - E.lhs a)).toNat
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : (M : ℤ) = A + (E.bound - E.lhs a) := Int.toNat_of_nonneg (by omega)
  have hMpos : 0 < M := by omega
  let s : V → ℤ := fun v => if a v then -1 else 1
  let L : V → Ineq V := fun v => if a v then Ineq.leOne v else Ineq.nonneg v
  have hle : ∀ v : V, E.coeff v * s v ≤ A := fun v => by
    refine le_trans ?_ (Finset.single_le_sum (f := fun u => |E.coeff u|)
      (fun _ _ => abs_nonneg _) (mem_univ v))
    cases h : a v <;> simp [s, h, le_abs_self, neg_le_abs]
  let k : V → ℕ := fun v => ((M : ℤ) - E.coeff v * s v).toNat
  have hk : ∀ v : V, (k v : ℤ) = M - E.coeff v * s v := fun v =>
    Int.toNat_of_nonneg (by have := hle v; omega)
  let J : Ineq V := E + ∑ v : V, k v • L v
  have hJ0 : InCGRound Γ 0 J := by
    refine (InCGRound.hyp hE).add (InCGRound.sum univ _ fun v _ => ?_)
    have hLv : InCGRound Γ 0 (L v) := by
      cases h : a v
      · simpa only [L, h, Bool.false_eq_true, ↓reduceIte] using InCGRound.nonneg v
      · simpa only [L, h, ↓reduceIte] using InCGRound.leOne v
    exact hLv.smul (k v)
  have hLcoeff : ∀ u : V, (L u).coeff = Finsupp.single u (s u) := fun u => by
    cases h : a u <;> simp [L, s, h]
  have hcoeff : J.coeff = (M : ℤ) • (forbidIneq univ a).coeff := by
    ext v
    have hsum_L : (∑ u : V, k u • L u).coeff v = (k v : ℤ) * s v := by
      simp only [Ineq.coeff_sum, Ineq.coeff_nsmul, hLcoeff, sum_apply,
        smul_apply, Finsupp.single_apply, nsmul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, mem_univ, ↓reduceIte]
    have hsum_F : (forbidIneq univ a).coeff v = s v := by
      simp only [forbidIneq, sum_apply, Finsupp.single_apply, Finset.sum_ite_eq,
        mem_univ, ↓reduceIte, s]
    rw [Ineq.coeff_add, add_apply, hsum_L, smul_apply, smul_eq_mul, hsum_F, hk v]
    cases h : a v <;> simp only [s, h, Bool.false_eq_true, ↓reduceIte] <;> ring
  have hLlhs : ∀ v : V, (L v).lhs a = (L v).bound := fun v => by
    cases h : a v <;> simp [L, h]
  have hlhsJ : J.lhs a = E.lhs a + ∑ v : V, (k v : ℤ) * (L v).bound := by
    simp only [J, Ineq.lhs_add, Ineq.lhs_sum, Ineq.lhs_nsmul, hLlhs]
  have hboundJ : J.bound = E.bound + ∑ v : V, (k v : ℤ) * (L v).bound := by
    simp only [J, Ineq.bound_add, Ineq.bound_sum, Ineq.bound_nsmul, nsmul_eq_mul]
  have hJM : J.lhs a = (M : ℤ) * ((forbidIneq univ a).bound - 1) := by
    rw [Ineq.lhs_of_coeff_eq_smul a hcoeff, forbidIneq_lhs_self]
  have hdiv : J.div M = forbidIneq univ a :=
    Ineq.div_eq_of hcoeff (by linarith) (by linarith)
  have hdvd : ∀ v : V, (M : ℤ) ∣ J.coeff v := fun v => by
    rw [hcoeff, smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  exact hdiv ▸ hJ0.div M hMpos hdvd

private theorem inCGRound_forbidIneq_of_insert {V : Type*} [DecidableEq V] {Γ : Set (Ineq V)}
    {r : ℕ} {S : Finset V} {u : V} (hu : u ∉ S) {a : V → Bool}
    (h0 : InCGRound Γ r (forbidIneq (insert u S) (Function.update a u false)))
    (h1 : InCGRound Γ r (forbidIneq (insert u S) (Function.update a u true))) :
    InCGRound Γ (r + 1) (forbidIneq S a) := by
  have hcongr : ∀ b : Bool,
      (∑ v ∈ S, if Function.update a u b v then Ineq.leOne v else Ineq.nonneg v) =
        ∑ v ∈ S, if a v then Ineq.leOne v else Ineq.nonneg v := fun b =>
    Finset.sum_congr rfl fun v hv => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hu)]
  have hI0 : forbidIneq (insert u S) (Function.update a u false) =
      Ineq.nonneg u + forbidIneq S a := by
    rw [forbidIneq_eq, forbidIneq_eq, sum_insert hu, Function.update_self, hcongr false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact add_left_comm _ _ _
  have hI1 : forbidIneq (insert u S) (Function.update a u true) =
      Ineq.leOne u + forbidIneq S a := by
    rw [forbidIneq_eq, forbidIneq_eq, sum_insert hu, Function.update_self, hcongr true]
    simp only [↓reduceIte]
    exact add_left_comm _ _ _
  have hsum : forbidIneq (insert u S) (Function.update a u false) +
      forbidIneq (insert u S) (Function.update a u true) =
      2 • forbidIneq S a - Ineq.contra := by
    rw [hI0, hI1, add_add_add_comm, Ineq.nonneg_add_leOne u, ← two_nsmul, add_comm,
      ← sub_eq_add_neg]
  have hcoeff : (2 • forbidIneq S a - Ineq.contra).coeff =
      ((2 : ℕ) : ℤ) • (forbidIneq S a).coeff := by
    simp [two_smul]
  have hdvd : ∀ v : V, ((2 : ℕ) : ℤ) ∣
      (forbidIneq (insert u S) (Function.update a u false) +
        forbidIneq (insert u S) (Function.update a u true)).coeff v := fun v => by
    rw [hsum, hcoeff, smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  have hdiv : (forbidIneq (insert u S) (Function.update a u false) +
      forbidIneq (insert u S) (Function.update a u true)).div 2 = forbidIneq S a := by
    rw [hsum]
    refine Ineq.div_eq_of hcoeff ?_ ?_
    · simp; omega
    · simp
  exact hdiv ▸ (h0.add h1).div 2 two_pos hdvd

private theorem inCGRound_forbidIneq_subset {V : Type*} [DecidableEq V] {Γ : Set (Ineq V)}
    {S : Finset V} {a₀ : V → Bool} :
    ∀ k : ℕ, ∀ {r : ℕ} {T : Finset V}, S ⊆ T → (T \ S).card = k →
      (∀ b : V → Bool, (∀ v ∈ S, b v = a₀ v) → InCGRound Γ r (forbidIneq T b)) →
      ∀ b : V → Bool, (∀ v ∈ S, b v = a₀ v) → InCGRound Γ (r + k) (forbidIneq S b) := by
  intro k
  induction k with
  | zero =>
    intro r T hST hcard hT b hb
    have hTS : T = S := by
      have hdiff : T \ S = ∅ := Finset.card_eq_zero.1 hcard
      exact subset_antisymm (sdiff_eq_empty_iff_subset.1 hdiff) hST
    simpa only [Nat.add_zero, hTS] using hT b hb
  | succ k ih =>
    intro r T hST hcard hT b hb
    have hne : (T \ S).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨u, hu⟩ := hne
    have huT : u ∈ T := (mem_sdiff.1 hu).1
    have huS : u ∉ S := (mem_sdiff.1 hu).2
    let T' : Finset V := T.erase u
    have hST' : S ⊆ T' := fun v hv => mem_erase.2 ⟨ne_of_mem_of_not_mem hv huS, hST hv⟩
    have hT'diff : T' \ S = (T \ S).erase u := by
      ext v
      simp only [T', mem_sdiff, mem_erase]
      tauto
    have hcard' : (T' \ S).card = k := by
      rw [hT'diff, card_erase_of_mem hu, hcard]
      omega
    have hstep : ∀ c : V → Bool, (∀ v ∈ S, c v = a₀ v) → InCGRound Γ (r + 1) (forbidIneq T' c) := by
      intro c hc
      have hins : insert u T' = T := insert_erase huT
      have huT' : u ∉ T' := notMem_erase u T
      refine inCGRound_forbidIneq_of_insert huT' ?_ ?_
      · rw [hins]
        exact hT _ fun v hv => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hv huS), hc v hv]
      · rw [hins]
        exact hT _ fun v hv => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hv huS), hc v hv]
    have hres := ih hST' hcard' hstep b hb
    rwa [show r + 1 + k = r + (k + 1) by omega] at hres

/-- **Bockmayr–Eisenbrand–Hartmann–Schulz `|V|`-Round Completeness**
([BockmayrEisenbrandHartmannSchulz1999]): every `{0, 1}`-unsatisfiable system `Γ : Set (Ineq V)`
derives `Ineq.contra` in round `Fintype.card V`. -/
theorem InCGRound.contra_of_unsat {V : Type*} [Fintype V] {Γ : Set (Ineq V)}
    (hunsat : ¬ ∃ σ : V → Bool, ∀ E ∈ Γ, E.Holds σ) :
    InCGRound Γ (Fintype.card V) Ineq.contra := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hne
  · have hfail : ∃ E ∈ Γ, ¬ E.Holds isEmptyElim := by
      by_contra h
      exact hunsat ⟨isEmptyElim, fun E hE => by_contra fun hne => h ⟨E, hE, hne⟩⟩
    obtain ⟨E, hE, hEn⟩ := hfail
    have hlhs : E.lhs isEmptyElim = 0 := by
      rw [Ineq.lhs_eq_sum]
      exact Finset.sum_eq_zero fun v _ => isEmptyElim v
    have hb : 1 ≤ E.bound := by
      rw [Ineq.Holds, hlhs] at hEn
      omega
    have hcontra : (⟨E.coeff, 1⟩ : Ineq V) = Ineq.contra := by
      ext v
      · exact isEmptyElim v
      · rfl
    rw [Fintype.card_eq_zero, ← hcontra]
    exact (InCGRound.hyp hE).weaken 1 hb
  · obtain ⟨v₀⟩ := hne
    have hround1 : ∀ b : V → Bool, InCGRound Γ 1 (forbidIneq univ b) := fun b =>
      inCGRound_one_forbidIneq_univ (by
        by_contra h
        exact hunsat ⟨b, fun E hE => by_contra fun hne => h ⟨E, hE, hne⟩⟩)
    have hcard : (univ \ ({v₀} : Finset V)).card = Fintype.card V - 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_singleton]
    have hround : 1 + (Fintype.card V - 1) = Fintype.card V := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
      omega
    have hconst (c : Bool) :
        InCGRound Γ (Fintype.card V) (forbidIneq {v₀} fun _ => c) := by
      rw [← hround]
      exact inCGRound_forbidIneq_subset (S := {v₀}) (a₀ := fun _ => c) (Fintype.card V - 1)
        (subset_univ _) hcard (fun b _ => hround1 b) (fun _ => c) (fun _ _ => rfl)
    have hsum : forbidIneq {v₀} (fun _ => false) + forbidIneq {v₀} (fun _ => true) =
        Ineq.contra := by
      rw [forbidIneq_eq, forbidIneq_eq, sum_singleton, sum_singleton]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [add_add_add_comm, Ineq.nonneg_add_leOne, add_assoc, add_neg_cancel, add_zero]
    exact hsum ▸ (hconst false).add (hconst true)

/-- Exact extremal worst-case Chvátal–Gomory refutation rank `n` on `{0, 1}^n` for all `n : ℕ`. -/
theorem extremal_unsat_cgRank_eq (n : ℕ) :
    (∀ Γ : Set (Ineq (Fin n)),
      (¬ ∃ σ : Fin n → Bool, ∀ E ∈ Γ, E.Holds σ) → InCGRound Γ n Ineq.contra) ∧
    (¬ ∃ σ : Fin n → Bool, ∀ E ∈ (halfCubeCornerSys n : Set (Ineq (Fin n))), E.Holds σ) ∧
    ∀ r < n, ¬ InCGRound (halfCubeCornerSys n : Set (Ineq (Fin n))) r Ineq.contra := by
  obtain ⟨hunsat, _, hlb⟩ := cch_cg_rank_exact_n n
  refine ⟨fun Γ h => ?_, ?_, hlb⟩
  · simpa only [Fintype.card_fin] using InCGRound.contra_of_unsat h
  · rintro ⟨σ, hσ⟩
    exact hunsat ⟨σ, fun E hE => hσ E (mem_coe.2 hE)⟩

/-- Sharp Chvátal–Gomory rank `min |V| (|V| + 1 - c.width)` for every entailed clause `c`. -/
theorem InCGRound.clause_of_forall_holds {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : Set (Ineq V)} {c : Clause V}
    (hc : ∀ σ : V → Bool, (∀ E ∈ Γ, E.Holds σ) → c.eval σ = true) :
    InCGRound Γ (min (Fintype.card V) (Fintype.card V + 1 - c.width)) c.toIneq := by
  by_cases htaut : ∃ v : V, (v, true) ∈ c.toFinset ∧ (v, false) ∈ c.toFinset
  · obtain ⟨v, ht, hf⟩ := htaut
    have hne : ((v, false) : Literal V) ≠ (v, true) := by simp
    have hf' : (v, false) ∈ c.toFinset.erase (v, true) := mem_erase.2 ⟨hne, hf⟩
    have hsplit : c.toIneq =
        ∑ l ∈ (c.toFinset.erase (v, true)).erase (v, false), l.toIneq := by
      rw [Clause.toIneq, ← add_sum_erase _ _ ht, ← add_sum_erase _ _ hf',
        Literal.toIneq_true, Literal.toIneq_false, ← add_assoc, ← add_assoc,
        add_assoc Ineq.contra, Ineq.nonneg_add_leOne, add_neg_cancel, zero_add]
    have h0 : InCGRound Γ 0 c.toIneq := by
      rw [hsplit]
      refine InCGRound.sum _ _ fun l _ => ?_
      obtain ⟨w, b⟩ := l
      cases b
      · exact .leOne w
      · exact .nonneg w
    exact h0.mono_round (Nat.zero_le _)
  · let S : Finset V := c.toFinset.image Prod.fst
    let a₀ : V → Bool := fun v => decide ((v, false) ∈ c.toFinset)
    have htoFinset : c.toFinset = S.image fun v => (v, !a₀ v) := by
      ext ⟨v, b⟩
      simp only [mem_image, S]
      constructor
      · intro hmem
        refine ⟨v, ⟨(v, b), hmem, rfl⟩, ?_⟩
        cases b
        · simp only [a₀, hmem, decide_true, Bool.not_true]
        · have hnf : (v, false) ∉ c.toFinset := fun hf => htaut ⟨v, hmem, hf⟩
          simp only [a₀, hnf, decide_false, Bool.not_false]
      · rintro ⟨w, ⟨⟨u, p⟩, hup, rfl⟩, heq⟩
        injection heq with hwu hpb
        subst hwu; subst hpb
        by_cases hf : (u, false) ∈ c.toFinset
        · simp only [a₀, hf, decide_true, Bool.not_true]
        · cases p
          · exact absurd hup hf
          · simp only [a₀, hf, decide_false, Bool.not_false, hup]
    have hinj : Function.Injective (fun v : V => (v, !a₀ v)) := fun _ _ h => congrArg Prod.fst h
    have hwidth : c.width = S.card := by
      rw [Clause.width, htoFinset, card_image_of_injective _ hinj]
    have htoIneq : c.toIneq = forbidIneq S a₀ := by
      rw [Clause.toIneq, forbidIneq_eq, htoFinset, sum_image fun _ _ _ _ h => hinj h]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      cases a₀ v <;> simp [Literal.toIneq]
    rcases S.eq_empty_or_nonempty with hS | hS
    · have hnil : c = [] := Clause.eq_nil_of_width_eq_zero (by rw [hwidth, hS, card_empty])
      have hunsat : ¬ ∃ σ : V → Bool, ∀ E ∈ Γ, E.Holds σ := by
        rintro ⟨σ, hσ⟩
        have := hc σ hσ
        rw [hnil] at this
        simp at this
      rw [hwidth, hS, card_empty, show min (Fintype.card V) (Fintype.card V + 1 - 0) =
          Fintype.card V by omega, hnil, Clause.toIneq_nil]
      exact InCGRound.contra_of_unsat hunsat
    · have hScard_pos : 1 ≤ S.card := card_pos.2 hS
      have hScard_le : S.card ≤ Fintype.card V := card_le_univ S
      have hdiff : (univ \ S).card = Fintype.card V - S.card := by
        rw [card_sdiff_of_subset (subset_univ S), card_univ]
      have hround : 1 + (Fintype.card V - S.card) =
          min (Fintype.card V) (Fintype.card V + 1 - c.width) := by
        rw [hwidth]
        omega
      have hround1 : ∀ b : V → Bool, (∀ v ∈ S, b v = a₀ v) →
          InCGRound Γ 1 (forbidIneq univ b) := by
        intro b hb
        refine inCGRound_one_forbidIneq_univ ?_
        by_contra h
        have hsat : ∀ E ∈ Γ, E.Holds b := fun E hE => by_contra fun hne => h ⟨E, hE, hne⟩
        have hce : c.eval b = true := hc b hsat
        obtain ⟨l, hl, hlb⟩ := (Clause.eval_eq_true_iff b c).1 hce
        have hl' : l ∈ S.image (fun v => (v, !a₀ v)) := htoFinset ▸ List.mem_toFinset.2 hl
        obtain ⟨v, hvS, rfl⟩ := mem_image.1 hl'
        have hv := hb v hvS
        cases hbv : a₀ v <;> simp [hv, hbv] at hlb
      rw [htoIneq, ← hround]
      exact inCGRound_forbidIneq_subset (S := S) (a₀ := a₀) (Fintype.card V - S.card)
        (subset_univ S) hdiff hround1 a₀ (fun _ _ => rfl)

/-- Functoriality of Chvátal–Gomory rounds under arbitrary variable relabelling `f : V → W`. -/
theorem InCGRound.relabel {V W : Type*} (f : V → W) {Γ : Set (Ineq V)} {r : ℕ} {I : Ineq V}
    (h : InCGRound Γ r I) : InCGRound (Ineq.relabel f '' Γ) r (I.relabel f) := by
  induction h with
  | hyp hI => exact .hyp ⟨_, hI, rfl⟩
  | nonneg v => exact Ineq.relabel_nonneg f v ▸ .nonneg (f v)
  | leOne v => exact Ineq.relabel_leOne f v ▸ .leOne (f v)
  | zero =>
    have h0 : (0 : Ineq V).relabel f = 0 := Ineq.ext (Finsupp.mapDomain_zero (f := f)) rfl
    exact h0 ▸ .zero
  | lift _ ih => exact ih.lift
  | @weaken _ I₀ b hb _ ih => exact InCGRound.weaken b (I := I₀.relabel f) hb ih
  | smul c _ ih => exact Ineq.relabel_nsmul f c _ ▸ ih.smul c
  | add _ _ ih1 ih2 => exact Ineq.relabel_add f _ _ ▸ ih1.add ih2
  | div c hc hdvd _ ih =>
    exact Ineq.relabel_div_of_dvd f hdvd ▸ ih.div c hc (Ineq.dvd_coeff_relabel f hdvd)

/-! ### 2. Chvátal Exact `K_n` Clique Rank, `PHP^m_n` Rank Pincer, and Edmonds Blossom -/

/-- Pairwise edge-packing inequalities `-xᵢ - xⱼ ≥ -1` (`i ≠ j`) of `K_n`. -/
@[expose] noncomputable def edgeCliqueSys (n : ℕ) : Set (Ineq (Fin n)) :=
  {I | ∃ i j : Fin n, i ≠ j ∧ I = Ineq.contra + (Ineq.leOne i + Ineq.leOne j)}

/-- Full clique inequality `∑ᵢ (-xᵢ) ≥ -1` on `K_n`. -/
@[expose] noncomputable def cliqueIneq (n : ℕ) : Ineq (Fin n) where
  coeff := ∑ i : Fin n, Finsupp.single i (-1 : ℤ)
  bound := -1

private noncomputable def subCliqueIneq {n : ℕ} (S : Finset (Fin n)) : Ineq (Fin n) where
  coeff := ∑ i ∈ S, Finsupp.single i (-1 : ℤ)
  bound := -1

private theorem subCliqueIneq_univ (n : ℕ) :
    subCliqueIneq (univ : Finset (Fin n)) = cliqueIneq n :=
  rfl

private theorem coeff_subCliqueIneq {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    (subCliqueIneq S).coeff v = if v ∈ S then (-1 : ℤ) else 0 := by
  simp only [subCliqueIneq, sum_apply, Finsupp.single_apply, Finset.sum_ite_eq]

private theorem inCGRound_subCliqueIneq {n : ℕ} :
    ∀ r : ℕ, ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ 2 ^ r + 1 →
      InCGRound (edgeCliqueSys n) r (subCliqueIneq S) := by
  intro r
  induction r with
  | zero =>
    intro S h1 h2
    have hle2 : S.card = 1 ∨ S.card = 2 := by omega
    rcases hle2 with hc1 | hc2
    · obtain ⟨i, rfl⟩ := card_eq_one.1 hc1
      have heq : subCliqueIneq ({i} : Finset (Fin n)) = Ineq.leOne i := by
        ext v
        · simp [subCliqueIneq]
        · rfl
      exact heq ▸ .leOne i
    · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hc2
      have heq : subCliqueIneq ({i, j} : Finset (Fin n)) =
          Ineq.contra + (Ineq.leOne i + Ineq.leOne j) := by
        ext v
        · simp [subCliqueIneq, sum_pair hij]
        · simp [subCliqueIneq]
      exact heq ▸ .hyp ⟨i, j, hij, rfl⟩
  | succ r ih =>
    intro S h1 h2
    by_cases hsmall : S.card ≤ 2 ^ r + 1
    · exact (ih S h1 hsmall).lift
    · set k : ℕ := 2 ^ r + 1
      set m : ℕ := S.card
      have hkm : k < m := by omega
      have hm2k : m < 2 * k := by
        have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
        omega
      set P : Finset (Finset (Fin n)) := S.powersetCard k
      have hsum_round : InCGRound (edgeCliqueSys n) r (∑ T ∈ P, subCliqueIneq T) :=
        InCGRound.sum P _ fun T hT => by
          have hTc : T.card = k := (mem_powersetCard.1 hT).2
          exact ih T (by omega) (by omega)
      set c : ℕ := (m - 1).choose (k - 1)
      have hcpos : 0 < c := Nat.choose_pos (by omega)
      have hcoeff : (∑ T ∈ P, subCliqueIneq T).coeff = (c : ℤ) • (subCliqueIneq S).coeff := by
        ext v
        simp only [Ineq.coeff_sum, sum_apply, coeff_subCliqueIneq,
          smul_apply, smul_eq_mul]
        by_cases hv : v ∈ S
        · simp only [hv, ↓reduceIte, mul_neg, mul_one]
          have hfilt : (∑ T ∈ P, if v ∈ T then (-1 : ℤ) else 0) =
              -((P.filter fun T => v ∈ T).card : ℤ) := by
            sum_ring [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
              apply_ite Neg.neg, neg_zero]
          have hcard_filt : (P.filter fun T => v ∈ T).card = c := by
            have hsub : (P.filter fun T => v ∈ T) = P.filter ({v} ⊆ ·) := by
              ext T
              simp [Finset.singleton_subset_iff]
            rw [hsub]
            simpa only [P, card_singleton] using
              Finset.card_filter_powersetCard_subset {v} S k (singleton_subset_iff.2 hv)
                (by rw [card_singleton]; omega)
          rw [hfilt, hcard_filt]
        · simp only [hv, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun T hT => ?_
          have hvT : v ∉ T := fun h => hv ((mem_powersetCard.1 hT).1 h)
          simp [hvT]
      have hbound : (∑ T ∈ P, subCliqueIneq T).bound = -(m.choose k : ℤ) := by
        simp [subCliqueIneq, P, card_powersetCard, m]
      have habs : m * c = m.choose k * k := by
        have h := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
      have hchoose_le : c ≤ m.choose k := by nlinarith
      have hchoose_lt : m.choose k < 2 * c := by nlinarith
      have hdiv : (∑ T ∈ P, subCliqueIneq T).div c = subCliqueIneq S := by
        refine Ineq.div_eq_of hcoeff ?_ ?_
        · rw [hbound]
          change (c : ℤ) * (-1 - 1) < -(m.choose k : ℤ)
          omega
        · rw [hbound]
          change -(m.choose k : ℤ) ≤ (c : ℤ) * (-1)
          omega
      have hdvd : ∀ v : Fin n, (c : ℤ) ∣ (∑ T ∈ P, subCliqueIneq T).coeff v := fun v => by
        rw [hcoeff, smul_apply, smul_eq_mul]
        exact dvd_mul_right _ _
      exact hdiv ▸ hsum_round.div c hcpos hdvd

private theorem edgeCliqueSys_holds_false {n : ℕ} {E : Ineq (Fin n)} (hE : E ∈ edgeCliqueSys n) :
    E.Holds (fun _ => false) := by
  obtain ⟨i, j, -, rfl⟩ := hE
  simp [Ineq.Holds, Ineq.lhs_eq_sum]

private theorem edgeCliqueSys_holds_single {n : ℕ} (i₀ : Fin n) {E : Ineq (Fin n)}
    (hE : E ∈ edgeCliqueSys n) : E.Holds (fun i => decide (i = i₀)) := by
  obtain ⟨i, j, hij, rfl⟩ := hE
  rw [Ineq.Holds, Ineq.lhs_add, Ineq.lhs_add, Ineq.bound_add, Ineq.bound_add,
    Ineq.lhs_contra, Ineq.lhs_leOne, Ineq.lhs_leOne]
  by_cases hi : i = i₀
  · subst hi
    simp [hij.symm]
  · by_cases hj : j = i₀ <;> simp [hi, hj]

private theorem lhs_single_eq_coeff {V : Type*} [DecidableEq V] (I : Ineq V) (v : V) :
    I.lhs (fun u => decide (u = v)) = I.coeff v := by
  rw [Ineq.lhs_eq_finsuppSum, Finsupp.sum]
  by_cases hv : v ∈ I.coeff.support
  · rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv; simp [huv]
    · intro hm; exact absurd hv hm
  · have h0 : I.coeff v = 0 := Finsupp.notMem_support_iff.1 hv
    rw [h0]
    refine Finset.sum_eq_zero fun u hu => ?_
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    simp [huv]

private theorem inCGRound_edgeCliqueSys_invariant {n r : ℕ} {I : Ineq (Fin n)}
    (h : InCGRound (edgeCliqueSys n) r I) :
    ((2 ^ r + 1 : ℕ) : ℤ) * I.bound ≤ ∑ i : Fin n, I.coeff i := by
  induction h with
  | hyp hE =>
    obtain ⟨i, j, -, rfl⟩ := hE
    rw [sum_coeff_pair]
    simp
  | nonneg v =>
    simp only [Ineq.bound_nonneg, mul_zero, Ineq.coeff_nonneg, Finsupp.single_apply,
      Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    omega
  | leOne v =>
    simp only [Ineq.bound_leOne, Ineq.coeff_leOne, Finsupp.single_apply, Finset.sum_ite_eq',
      mem_univ, ↓reduceIte]
    omega
  | zero => simp
  | @lift r₀ I₀ h₀ ih =>
    have hb0 : I₀.bound ≤ 0 := by
      have hh := h₀.holds fun _ hE => edgeCliqueSys_holds_false hE
      rw [Ineq.Holds, Ineq.lhs_eq_sum] at hh
      simpa using hh
    have hpow : ((2 ^ r₀ + 1 : ℕ) : ℤ) ≤ ((2 ^ (r₀ + 1) + 1 : ℕ) : ℤ) := by
      push_cast [pow_succ]
      have : (0 : ℤ) ≤ 2 ^ r₀ := by positivity
      linarith
    exact (mul_le_mul_of_nonpos_right hpow hb0).trans ih
  | @weaken r₀ _ b hb _ ih =>
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans ih
  | smul c _ ih =>
    simp only [Ineq.bound_nsmul, Ineq.coeff_nsmul, smul_apply, nsmul_eq_mul,
      ← Finset.mul_sum]
    nlinarith
  | add _ _ ih1 ih2 =>
    simp only [Ineq.bound_add, Ineq.coeff_add, add_apply, Finset.sum_add_distrib]
    linarith
  | @div r₀ I₀ c hc hdvd h₀ ih =>
    set b' : ℤ := (I₀.div c).bound
    set S' : ℤ := ∑ i : Fin n, (I₀.div c).coeff i
    have hdiv_r : InCGRound (edgeCliqueSys n) (r₀ + 1) (I₀.div c) := h₀.div c hc hdvd
    have hb'0 : b' ≤ 0 := by
      have hh := hdiv_r.holds fun _ hE => edgeCliqueSys_holds_false hE
      rw [Ineq.Holds, Ineq.lhs_eq_sum] at hh
      simpa [b'] using hh
    by_cases hzero : b' = 0
    · have hnn : ∀ i : Fin n, 0 ≤ (I₀.div c).coeff i := fun i => by
        have hh := hdiv_r.holds fun _ hE => edgeCliqueSys_holds_single i hE
        rw [Ineq.Holds, lhs_single_eq_coeff] at hh
        change b' ≤ (I₀.div c).coeff i at hh
        omega
      have hS' : 0 ≤ S' := Finset.sum_nonneg fun i _ => hnn i
      rw [hzero, mul_zero]
      exact hS'
    · have hb'neg : b' ≤ -1 := by omega
      have hsum_mul : (∑ i : Fin n, I₀.coeff i) = (c : ℤ) * S' := by
        simp only [S', Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Ineq.coeff_div, Int.mul_ediv_cancel' (hdvd i)]
      have hstrict : (c : ℤ) * (b' - 1) < I₀.bound := by
        have hnot : ¬ ((I₀.div c).bound ≤ b' - 1) := by omega
        rwa [Ineq.bound_div_le_iff hc, not_le] at hnot
      have hcpos : (0 : ℤ) < c := by exact_mod_cast hc
      have hmul_lt : (c : ℤ) * (((2 ^ r₀ + 1 : ℕ) : ℤ) * (b' - 1)) < (c : ℤ) * S' := by
        have h2pos : (0 : ℤ) < ((2 ^ r₀ + 1 : ℕ) : ℤ) := by positivity
        have h1 : ((2 ^ r₀ + 1 : ℕ) : ℤ) * ((c : ℤ) * (b' - 1)) <
            ((2 ^ r₀ + 1 : ℕ) : ℤ) * I₀.bound := mul_lt_mul_of_pos_left hstrict h2pos
        linarith
      have hlt : ((2 ^ r₀ + 1 : ℕ) : ℤ) * (b' - 1) < S' := lt_of_mul_lt_mul_left hmul_lt hcpos.le
      have hstep : ((2 ^ (r₀ + 1) + 1 : ℕ) : ℤ) * b' ≤ ((2 ^ r₀ + 1 : ℕ) : ℤ) * (b' - 1) + 1 := by
        push_cast [pow_succ]
        have h2nn : (0 : ℤ) ≤ 2 ^ r₀ := by positivity
        nlinarith
      omega

/-- **Chvátal Exact `K_n` Clique Rank Characterization (`iff`)** ([Chvatal1973]): for all `n r : ℕ`,
`InCGRound (edgeCliqueSys n) r (cliqueIneq n) ↔ n ≤ 2 ^ r + 1`. -/
theorem inCGRound_cliqueIneq_iff {n r : ℕ} :
    InCGRound (edgeCliqueSys n) r (cliqueIneq n) ↔ n ≤ 2 ^ r + 1 := by
  constructor
  · intro h
    have hinv := inCGRound_edgeCliqueSys_invariant h
    have hsum : (∑ i : Fin n, (cliqueIneq n).coeff i) = -(n : ℤ) := by
      simp [cliqueIneq, Finsupp.single_apply]
    have hb : (cliqueIneq n).bound = -1 := rfl
    rw [hsum, hb] at hinv
    omega
  · intro hle
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : cliqueIneq 0 = ⟨0, -1⟩ := by
        ext v
        · exact v.elim0
        · rfl
      rw [h0]
      exact (InCGRound.zero.weaken (-1) (by decide)).mono_round (Nat.zero_le r)
    · exact inCGRound_subCliqueIneq r univ
        (by simpa using Nat.succ_le_of_lt hn) (by simpa using hle)

/-- Exact Chvátal–Gomory rank `Nat.clog 2 (n - 1)` of `cliqueIneq n` over `edgeCliqueSys n`. -/
theorem inCGRound_cliqueIneq_clog {n : ℕ} :
    InCGRound (edgeCliqueSys n) (Nat.clog 2 (n - 1)) (cliqueIneq n) ∧
      ∀ r < Nat.clog 2 (n - 1), ¬ InCGRound (edgeCliqueSys n) r (cliqueIneq n) := by
  have hiff : ∀ r : ℕ, n ≤ 2 ^ r + 1 ↔ Nat.clog 2 (n - 1) ≤ r := fun r =>
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).trans Nat.sub_le_iff_le_add).symm
  refine ⟨inCGRound_cliqueIneq_iff.2 ((hiff _).2 le_rfl), fun r hr hder => ?_⟩
  have hle := (hiff r).1 (inCGRound_cliqueIneq_iff.1 hder)
  omega

/-- Logarithmic Chvátal–Gomory refutation rank `Nat.clog 2 (m - 1)` of clausal `PHP^m_n` (`n < m`),
with round-`0` impossibility whenever `2 ≤ n`. -/
theorem inCGRound_pigeonhole_pincer {m n : ℕ} (hnm : n < m) :
    InCGRound (CNF.pigeonhole m n).toIneqs (Nat.clog 2 (m - 1)) Ineq.contra ∧
      (2 ≤ n → ¬ InCGRound (CNF.pigeonhole m n).toIneqs 0 Ineq.contra) := by
  set r : ℕ := Nat.clog 2 (m - 1)
  constructor
  · have hclique : InCGRound (edgeCliqueSys m) r (cliqueIneq m) :=
      inCGRound_cliqueIneq_clog.1
    have hhole : ∀ j : Fin n,
        InCGRound (CNF.pigeonhole m n).toIneqs r ((cliqueIneq m).relabel fun i => (i, j)) := by
      intro j
      refine (hclique.relabel fun i => (i, j)).mono_set ?_
      rintro _ ⟨_, ⟨i, i', hii', rfl⟩, rfl⟩
      rw [Ineq.relabel_add, Ineq.relabel_add, Ineq.relabel_contra, Ineq.relabel_leOne,
        Ineq.relabel_leOne]
      rcases lt_or_gt_of_ne hii' with hlt | hgt
      · exact ⟨_, CNF.mem_pigeonhole.2 (Or.inr ⟨i, i', j, hlt, rfl⟩),
          CNF.toIneq_holeClause hii' j⟩
      · refine ⟨_, CNF.mem_pigeonhole.2 (Or.inr ⟨i', i, j, hgt, rfl⟩), ?_⟩
        rw [CNF.toIneq_holeClause hii'.symm j, add_comm (Ineq.leOne _)]
    have hpig : ∀ i : Fin m,
        InCGRound (CNF.pigeonhole m n).toIneqs r (Ineq.contra + ∑ j : Fin n, Ineq.nonneg (i, j)) :=
      fun i => by
        rw [← CNF.toIneq_pigeonClause i]
        exact (InCGRound.hyp (CNF.toIneq_mem_toIneqs (CNF.mem_pigeonhole.2 (Or.inl ⟨i, rfl⟩)))
          ).mono_round (Nat.zero_le r)
    have hsum : InCGRound (CNF.pigeonhole m n).toIneqs r
        ((∑ i : Fin m, (Ineq.contra + ∑ j : Fin n, Ineq.nonneg (i, j))) +
          ∑ j : Fin n, (cliqueIneq m).relabel fun i => (i, j)) :=
      (InCGRound.sum univ _ fun i _ => hpig i).add (InCGRound.sum univ _ fun j _ => hhole j)
    have hcoeff : ((∑ i : Fin m, (Ineq.contra + ∑ j : Fin n, Ineq.nonneg (i, j))) +
        ∑ j : Fin n, (cliqueIneq m).relabel fun i => (i, j)).coeff = 0 := by
      simp only [Ineq.coeff_add, Ineq.coeff_sum, Ineq.coeff_contra, Ineq.coeff_nonneg, zero_add,
        Ineq.coeff_relabel, cliqueIneq, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
      rw [Finset.sum_comm (s := (univ : Finset (Fin n)))]
      simp only [Finsupp.single_neg, Finset.sum_neg_distrib, add_neg_cancel]
    have hbound : 1 ≤ ((∑ i : Fin m, (Ineq.contra + ∑ j : Fin n, Ineq.nonneg (i, j))) +
        ∑ j : Fin n, (cliqueIneq m).relabel fun i => (i, j)).bound := by
      simp only [Ineq.bound_add, Ineq.bound_sum, Ineq.bound_contra, Ineq.bound_nonneg,
        Ineq.bound_relabel, cliqueIneq, sum_const_zero, add_zero, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, mul_neg]
      omega
    have hcontra : (⟨((∑ i : Fin m, (Ineq.contra + ∑ j : Fin n, Ineq.nonneg (i, j))) +
        ∑ j : Fin n, (cliqueIneq m).relabel fun i => (i, j)).coeff, 1⟩ :
        Ineq (Fin m × Fin n)) = Ineq.contra :=
      Ineq.ext hcoeff rfl
    exact hcontra ▸ hsum.weaken 1 hbound
  · intro hn2 h0
    have hinv := inCGRound_zero_mul_bound_le_sum (D := (n : ℤ)) (by omega) ?_ h0
    · simp only [Ineq.bound_contra, mul_one, Ineq.coeff_contra, FunLike.coe_zero, Pi.zero_apply,
        sum_const_zero] at hinv
      omega
    · rintro E ⟨c, hc, rfl⟩
      rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
      · rw [CNF.toIneq_pigeonClause i]
        have hsum : (∑ x : Fin m × Fin n,
            (Ineq.contra + ∑ j : Fin n, Ineq.nonneg (i, j)).coeff x) = (n : ℤ) := by
          simp only [Ineq.coeff_add, Ineq.coeff_contra, zero_add, Ineq.coeff_sum, Ineq.coeff_nonneg,
            sum_apply, Finsupp.single_apply]
          rw [Finset.sum_comm]
          simp
        rw [hsum]
        simp
      · rw [CNF.toIneq_holeClause hii'.ne j, sum_coeff_pair]
        simp only [Ineq.bound_add, Ineq.bound_contra, Ineq.bound_leOne]
        omega

/-- Matching degree constraints `∑_{e ∋ u} (-xₑ) ≥ -1` on `K_m`. -/
@[expose] noncomputable def degreeOneMatchingSys (m : ℕ) : Set (Ineq (CountEdge m)) :=
  {I | ∃ u : Fin m,
    I = ⟨∑ e : CountEdge m, if e.fst = u ∨ e.snd = u then Finsupp.single e (-1 : ℤ) else 0, -1⟩}

/-- Edmonds' odd-clique blossom inequality `∑_{e ∈ E(K_{2k+1})} (-xₑ) ≥ -k`. -/
@[expose] noncomputable def blossomIneq (k : ℕ) : Ineq (CountEdge (2 * k + 1)) where
  coeff := ∑ e : CountEdge (2 * k + 1), Finsupp.single e (-1 : ℤ)
  bound := -(k : ℤ)

private noncomputable def degIneq {m : ℕ} (u : Fin m) : Ineq (CountEdge m) where
  coeff := ∑ e : CountEdge m, if e.fst = u ∨ e.snd = u then Finsupp.single e (-1 : ℤ) else 0
  bound := -1

private theorem coeff_incidentSum_apply {m : ℕ} (u : Fin m) (c : ℤ) (e : CountEdge m) :
    (∑ e' : CountEdge m, (if e'.fst = u ∨ e'.snd = u then Finsupp.single e' c else 0) e) =
      if e.fst = u ∨ e.snd = u then c else 0 := by
  rw [Finset.sum_eq_single e]
  · by_cases h : e.fst = u ∨ e.snd = u <;> simp [h]
  · intro e' _ he'
    by_cases h : e'.fst = u ∨ e'.snd = u <;> simp [h, he']
  · intro hm; exact absurd (mem_univ e) hm

private theorem sum_incident_edge_int {m : ℕ} (e : CountEdge m) (c : ℤ) :
    (∑ u : Fin m, if e.fst = u ∨ e.snd = u then c else 0) = 2 * c := by
  have hsplit : ∀ u : Fin m,
      (if e.fst = u ∨ e.snd = u then c else 0) =
        (if e.fst = u then c else 0) + (if e.snd = u then c else 0) := fun u => by
    by_cases h1 : e.fst = u
    · have h2 : e.snd ≠ u := h1 ▸ e.property.ne'
      simp [h1, h2]
    · by_cases h2 : e.snd = u <;> simp [h1, h2]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  ring

private def starEdge {k : ℕ} (u : Fin (2 * k + 1)) (i : Fin (2 * k)) : CountEdge (2 * k + 1) :=
  countEdgeOfNe u (u.succAbove i) (u.succAbove_ne i).symm

private theorem starEdge_injective {k : ℕ} (u : Fin (2 * k + 1)) :
    Function.Injective (starEdge u) := by
  intro i j hij
  rcases (countEdgeOfNe_eq_iff _ _).1 hij with ⟨-, h⟩ | ⟨h, -⟩
  · exact Fin.succAbove_right_injective h
  · exact absurd h.symm (u.succAbove_ne j)

private theorem mem_range_starEdge_iff {k : ℕ} (u : Fin (2 * k + 1)) (e : CountEdge (2 * k + 1)) :
    (∃ i : Fin (2 * k), starEdge u i = e) ↔ e.fst = u ∨ e.snd = u := by
  constructor
  · rintro ⟨i, hi⟩
    rcases (countEdgeOfNe_eq_edge_iff _ e).1 hi with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
  · rintro (h | h)
    · have hne : e.snd ≠ u := h ▸ e.property.ne'
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
      refine ⟨i, (countEdgeOfNe_eq_edge_iff _ e).2 (Or.inl ⟨h.symm, hi⟩)⟩
    · have hne : e.fst ≠ u := h ▸ e.property.ne
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
      refine ⟨i, (countEdgeOfNe_eq_edge_iff _ e).2 (Or.inr ⟨h.symm, hi⟩)⟩

private theorem relabel_cliqueIneq_starEdge {k : ℕ} (u : Fin (2 * k + 1)) :
    (cliqueIneq (2 * k)).relabel (starEdge u) = degIneq u := by
  refine Ineq.ext ?_ rfl
  ext e
  simp only [Ineq.coeff_relabel, cliqueIneq, degIneq, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single, sum_apply, coeff_incidentSum_apply]
  by_cases h : e.fst = u ∨ e.snd = u
  · obtain ⟨i₀, hi₀⟩ := (mem_range_starEdge_iff u e).2 h
    simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hi
      have hne : starEdge u i ≠ e := fun heq => hi (starEdge_injective u (heq.trans hi₀.symm))
      simp [hne]
    · intro hm; exact absurd (mem_univ i₀) hm
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : starEdge u i ≠ e := fun heq => h ((mem_range_starEdge_iff u e).1 ⟨i, heq⟩)
    simp [hne]

private theorem sum_incident_eq_two_mul_k {k : ℕ} (u : Fin (2 * k + 1)) :
    (∑ e : CountEdge (2 * k + 1), if e.fst = u ∨ e.snd = u then (1 : ℤ) else 0) = 2 * k := by
  have hcast : (∑ e : CountEdge (2 * k + 1), if e.fst = u ∨ e.snd = u then (1 : ℤ) else 0) =
      ((univ.filter fun e : CountEdge (2 * k + 1) => e.fst = u ∨ e.snd = u).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e.fst = u ∨ e.snd = u <;> simp [h]
  have hbij : (univ.filter fun e : CountEdge (2 * k + 1) => e.fst = u ∨ e.snd = u).card =
      (univ : Finset (Fin (2 * k))).card := by
    symm
    refine Finset.card_bij (fun i _ => starEdge u i) ?_ ?_ ?_
    · intro i _
      exact mem_filter.2 ⟨mem_univ _, (mem_range_starEdge_iff u _).1 ⟨i, rfl⟩⟩
    · intro i₁ _ i₂ _ h
      exact starEdge_injective u h
    · intro e he
      obtain ⟨i, hi⟩ := (mem_range_starEdge_iff u e).2 (mem_filter.1 he).2
      exact ⟨i, mem_univ i, hi⟩
  rw [hcast, hbij, card_univ, Fintype.card_fin]
  push_cast
  ring

private theorem card_countEdge_odd (k : ℕ) :
    Fintype.card (CountEdge (2 * k + 1)) = k * (2 * k + 1) := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel,
    show (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) by ring, Nat.mul_div_cancel_left _ two_pos]

private theorem sum_degIneq_coeff (k : ℕ) :
    (∑ u : Fin (2 * k + 1), degIneq u).coeff = (2 : ℤ) • (blossomIneq k).coeff := by
  ext e
  simp only [Ineq.coeff_sum, degIneq, blossomIneq, sum_apply, smul_apply,
    smul_eq_mul, coeff_incidentSum_apply, sum_incident_edge_int]
  have hblossom : (∑ e' : CountEdge (2 * k + 1), Finsupp.single e' (-1 : ℤ) e) = -1 := by
    simp [Finsupp.single_apply]
  rw [hblossom]

private theorem sum_degIneq_div_two (k : ℕ) :
    (∑ u : Fin (2 * k + 1), degIneq u).div 2 = blossomIneq k := by
  refine Ineq.div_eq_of (sum_degIneq_coeff k) ?_ ?_
  · simp [degIneq, blossomIneq]; omega
  · simp [degIneq, blossomIneq]

private theorem two_dvd_sum_degIneq_coeff (k : ℕ) (e : CountEdge (2 * k + 1)) :
    ((2 : ℕ) : ℤ) ∣ (∑ u : Fin (2 * k + 1), degIneq u).coeff e := by
  rw [sum_degIneq_coeff k, smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

/-- **Edmonds (1965) / Chvátal (1973) Exact Rank-`1` Odd-Clique Blossom Theorem** (`k ≥ 1`). -/
theorem edmonds_blossom_cgRank_exact_one {k : ℕ} (hk : 1 ≤ k) :
    InCGRound (degreeOneMatchingSys (2 * k + 1)) 1 (blossomIneq k) ∧
      ¬ InCGRound (degreeOneMatchingSys (2 * k + 1)) 0 (blossomIneq k) := by
  constructor
  · have hsum : InCGRound (degreeOneMatchingSys (2 * k + 1)) 0
        (∑ u : Fin (2 * k + 1), degIneq u) :=
      InCGRound.sum univ _ fun u _ => .hyp ⟨u, rfl⟩
    exact sum_degIneq_div_two k ▸ hsum.div 2 two_pos (two_dvd_sum_degIneq_coeff k)
  · intro h0
    have hinv := inCGRound_zero_mul_bound_le_sum (D := (2 * k : ℤ)) (by omega) ?_ h0
    · have hsum : (∑ e : CountEdge (2 * k + 1), (blossomIneq k).coeff e) =
          -((k * (2 * k + 1) : ℕ) : ℤ) := by
        simp only [blossomIneq, sum_apply, Finsupp.single_apply, Finset.sum_ite_eq,
          mem_univ, ↓reduceIte, sum_const, card_univ, card_countEdge_odd, nsmul_eq_mul, mul_neg,
          mul_one]
      have hb : (blossomIneq k).bound = -(k : ℤ) := rfl
      rw [hsum, hb] at hinv
      push_cast at hinv
      nlinarith
    · rintro _ ⟨u, rfl⟩
      have hsum : (∑ e : CountEdge (2 * k + 1), (degIneq u).coeff e) = -(2 * k : ℤ) := by
        simp only [degIneq, sum_apply, coeff_incidentSum_apply]
        have hneg : (∑ e : CountEdge (2 * k + 1), if e.fst = u ∨ e.snd = u then (-1 : ℤ) else 0) =
            -(∑ e : CountEdge (2 * k + 1), if e.fst = u ∨ e.snd = u then (1 : ℤ) else 0) := by
          sum_ring [apply_ite Neg.neg, neg_zero]
        rw [hneg, sum_incident_eq_two_mul_k]
      change (2 * k : ℤ) * (degIneq u).bound ≤ ∑ e : CountEdge (2 * k + 1), (degIneq u).coeff e
      rw [hsum]
      simp [degIneq]

private theorem derivableInSize_subCliqueIneq {n : ℕ} {P : Finset (Fin n)} (hP : P.Nonempty) :
    DerivableInSize (edgeCliqueSys n) (subCliqueIneq P) (#P * (#P + 3)) := by
  induction hP using Finset.Nonempty.cons_induction with
  | singleton a =>
    have heq : subCliqueIneq ({a} : Finset (Fin n)) = Ineq.leOne a := by
      ext v <;> simp [subCliqueIneq]
    exact heq ▸ (DerivableInSize.leOne a).mono (by simp)
  | cons a P ha hP ih =>
    have hedges : ∀ i ∈ P,
        DerivableInSize (edgeCliqueSys n) (Ineq.contra + (Ineq.leOne i + Ineq.leOne a)) 1 :=
      fun i hi => .hyp ⟨i, a, ne_of_mem_of_not_mem hi ha, rfl⟩
    have hd := ((ih.smul #P hP.card_pos).add_sum P hedges).add (DerivableInSize.leOne a)
    have hcoeff : (#P • subCliqueIneq P +
        ∑ i ∈ P, (Ineq.contra + (Ineq.leOne i + Ineq.leOne a)) + Ineq.leOne a).coeff =
        ((#P + 1 : ℕ) : ℤ) • (subCliqueIneq (cons a P ha)).coeff := by
      ext v
      simp only [Ineq.coeff_add, Ineq.coeff_nsmul, Ineq.coeff_sum, Ineq.coeff_contra,
        Ineq.coeff_leOne, add_apply, smul_apply, FunLike.coe_zero, Pi.zero_apply,
        sum_apply, coeff_subCliqueIneq, Finsupp.single_apply, nsmul_eq_mul,
        smul_eq_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_cons]
      by_cases hva : v = a
      · subst hva
        simp only [ha, ↓reduceIte, mul_zero, zero_add, sum_const, nsmul_eq_mul, true_or]
        push_cast
        ring
      · by_cases hvP : v ∈ P
        · simp only [hvP, hva, ↓reduceIte, sum_const_zero, add_zero, or_true]
          push_cast
          ring
        · simp [hva, hvP]
    have hbound : (#P • subCliqueIneq P +
        ∑ i ∈ P, (Ineq.contra + (Ineq.leOne i + Ineq.leOne a)) + Ineq.leOne a).bound =
        -(2 * (#P : ℤ) + 1) := by
      simp [subCliqueIneq]
      ring
    have hdvd : ∀ v : Fin n, ((#P + 1 : ℕ) : ℤ) ∣
        (#P • subCliqueIneq P +
          ∑ i ∈ P, (Ineq.contra + (Ineq.leOne i + Ineq.leOne a)) + Ineq.leOne a).coeff v :=
      fun v => by
        rw [hcoeff, smul_apply, smul_eq_mul]
        exact dvd_mul_right _ _
    have hdiv_eq : (#P • subCliqueIneq P +
        ∑ i ∈ P, (Ineq.contra + (Ineq.leOne i + Ineq.leOne a)) + Ineq.leOne a).div (#P + 1) =
        subCliqueIneq (cons a P ha) := by
      refine Ineq.div_eq_of hcoeff ?_ ?_
      · rw [hbound]
        change ((#P + 1 : ℕ) : ℤ) * (-1 - 1) < -(2 * (#P : ℤ) + 1)
        push_cast
        omega
      · rw [hbound]
        change -(2 * (#P : ℤ) + 1) ≤ ((#P + 1 : ℕ) : ℤ) * (-1)
        push_cast
        omega
    have hdiv := hdiv_eq ▸ hd.div (#P + 1) (Nat.succ_pos _) hdvd
    exact hdiv.mono (le_of_eq (by rw [card_cons]; ring))

private theorem toIneq_atMostOneClause {m : ℕ} {u v w : Fin m} (hvw : v ≠ w) (huv : u ≠ v)
    (huw : u ≠ w) :
    (CNF.atMostOneClause u v w huv huw).toIneq =
      Ineq.contra + (Ineq.leOne (countEdgeOfNe u v huv) + Ineq.leOne (countEdgeOfNe u w huw)) := by
  have hne : countEdgeOfNe u v huv ≠ countEdgeOfNe u w huw := by
    intro h
    rcases (countEdgeOfNe_eq_iff huv huw).1 h with ⟨-, hvw'⟩ | ⟨huw', -⟩
    · exact hvw hvw'
    · exact huw huw'
  rw [Clause.toIneq_of_nodup (by simp [CNF.atMostOneClause, hne])]
  simp [CNF.atMostOneClause]

private theorem relabel_edgeCliqueSys_subset_countTwo {k : ℕ} (u : Fin (2 * k + 1)) :
    Ineq.relabel (starEdge u) '' edgeCliqueSys (2 * k) ⊆ (CNF.countTwo (2 * k + 1)).toIneqs := by
  rintro _ ⟨_, ⟨i, j, hij, rfl⟩, rfl⟩
  rw [Ineq.relabel_add, Ineq.relabel_add, Ineq.relabel_contra, Ineq.relabel_leOne,
    Ineq.relabel_leOne]
  have hne : u.succAbove i ≠ u.succAbove j := fun h => hij (Fin.succAbove_right_injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨_, CNF.mem_countTwo.2 (Or.inr ⟨u, u.succAbove i, u.succAbove j, hlt,
        (u.succAbove_ne i).symm, (u.succAbove_ne j).symm, rfl⟩),
      toIneq_atMostOneClause hne (u.succAbove_ne i).symm (u.succAbove_ne j).symm⟩
  · refine ⟨_, CNF.mem_countTwo.2 (Or.inr ⟨u, u.succAbove j, u.succAbove i, hgt,
        (u.succAbove_ne j).symm, (u.succAbove_ne i).symm, rfl⟩), ?_⟩
    rw [toIneq_atMostOneClause hne.symm (u.succAbove_ne j).symm (u.succAbove_ne i).symm,
      add_comm (Ineq.leOne _)]
    rfl

private theorem toIneq_atLeastOneClause {m : ℕ} (u : Fin m) :
    (CNF.atLeastOneClause u).toIneq =
      ⟨∑ e : CountEdge m, if e.fst = u ∨ e.snd = u then Finsupp.single e (1 : ℤ) else 0, 1⟩ := by
  have hmem : (CNF.atLeastOneClause u).toFinset =
      (univ.filter fun e : CountEdge m => e.fst = u ∨ e.snd = u).image (·, true) := by
    ext ⟨e, b⟩
    simp only [List.mem_toFinset, CNF.atLeastOneClause, List.mem_filterMap, List.mem_finRange,
      true_and, mem_image, mem_filter, mem_univ]
    constructor
    · rintro ⟨v, hv⟩
      split_ifs at hv with huv
      · injection hv with hpair
        injection hpair with he hb
        subst he; subst hb
        refine ⟨countEdgeOfNe u v huv, ?_, rfl⟩
        rcases (countEdgeOfNe_eq_edge_iff huv _).1 rfl with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inl h1.symm
        · exact Or.inr h1.symm
    · rintro ⟨e', he', heq⟩
      injection heq with he hb
      subst he; subst hb
      rcases he' with h | h
      · refine ⟨e'.snd, ?_⟩
        have huv : u ≠ e'.snd := h ▸ e'.property.ne
        simp [huv, (countEdgeOfNe_eq_edge_iff huv e').2 (Or.inl ⟨h.symm, rfl⟩)]
      · refine ⟨e'.fst, ?_⟩
        have huv : u ≠ e'.fst := h ▸ e'.property.ne'
        simp [huv, (countEdgeOfNe_eq_edge_iff huv e').2 (Or.inr ⟨h.symm, rfl⟩)]
  rw [Clause.toIneq, hmem, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  refine Ineq.ext ?_ ?_
  · simp only [Ineq.coeff_add, Ineq.coeff_contra, zero_add, Ineq.coeff_sum, Literal.toIneq_true,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e.fst = u ∨ e.snd = u <;> simp [h]
  · simp [Literal.toIneq_true]

private theorem two_smul_blossom_add_sum_atLeastOne (k : ℕ) :
    2 • blossomIneq k + ∑ u : Fin (2 * k + 1), (CNF.atLeastOneClause u).toIneq = Ineq.contra := by
  refine Ineq.ext ?_ ?_
  · ext e
    simp only [Ineq.coeff_add, Ineq.coeff_nsmul, Ineq.coeff_sum, toIneq_atLeastOneClause,
      blossomIneq, Ineq.coeff_contra, add_apply, smul_apply,
      sum_apply, nsmul_eq_mul, FunLike.coe_zero, Pi.zero_apply,
      coeff_incidentSum_apply, sum_incident_edge_int]
    have hblossom : (∑ e' : CountEdge (2 * k + 1), Finsupp.single e' (-1 : ℤ) e) = -1 := by
      simp [Finsupp.single_apply]
    rw [hblossom]
    ring
  · simp only [Ineq.bound_add, Ineq.bound_nsmul, Ineq.bound_sum, toIneq_atLeastOneClause,
      blossomIneq, Ineq.bound_contra, nsmul_eq_mul, sum_const, card_univ, Fintype.card_fin]
    omega

/-- Cubic `16 (k + 1) ^ 3`-line Cutting Planes refutation and `Nat.clog 2 (2 * k - 1) + 1`
Chvátal–Gomory rank bound for `CNF.countTwo (2 * k + 1)`. -/
theorem refutableInSize_and_cgRank_countTwo (k : ℕ) :
    RefutableInSize (CNF.countTwo (2 * k + 1)).toIneqs (16 * (k + 1) ^ 3) ∧
      InCGRound (CNF.countTwo (2 * k + 1)).toIneqs (Nat.clog 2 (2 * k - 1) + 1) Ineq.contra ∧
      (1 ≤ k → ¬ InCGRound (CNF.countTwo (2 * k + 1)).toIneqs 0 Ineq.contra) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hnil : CNF.atLeastOneClause (⟨0, by decide⟩ : Fin 1) = [] := by decide
    have hmem : Ineq.contra ∈ (CNF.countTwo 1).toIneqs := by
      refine ⟨[], ?_, Clause.toIneq_nil⟩
      rw [← hnil]
      exact CNF.mem_countTwo.2 (Or.inl ⟨⟨0, by decide⟩, rfl⟩)
    exact ⟨(DerivableInSize.hyp hmem).mono (by decide),
      (InCGRound.hyp hmem).mono_round (Nat.zero_le _), fun h => by omega⟩
  · have hk1 : 1 ≤ k := hk
    refine ⟨?_, ?_, fun _ => ?_⟩
    · have hdeg : ∀ u : Fin (2 * k + 1),
          DerivableInSize (CNF.countTwo (2 * k + 1)).toIneqs (degIneq u)
            (2 * k * (2 * k + 3)) := fun u => by
        have hcl : DerivableInSize (edgeCliqueSys (2 * k)) (cliqueIneq (2 * k))
            (2 * k * (2 * k + 3)) := by
          have hne : (univ : Finset (Fin (2 * k))).Nonempty :=
            univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩
          rw [← subCliqueIneq_univ]
          simpa only [card_univ, Fintype.card_fin] using derivableInSize_subCliqueIneq hne
        exact (relabel_cliqueIneq_starEdge u ▸ hcl.relabel (starEdge u)).mono_set
          (relabel_edgeCliqueSys_subset_countTwo u)
      have hneU : (univ : Finset (Fin (2 * k + 1))).Nonempty :=
        univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩
      have hsum : DerivableInSize (CNF.countTwo (2 * k + 1)).toIneqs
          (∑ u : Fin (2 * k + 1), degIneq u)
          ((2 * k + 1) * (2 * k * (2 * k + 3) + 1)) := by
        simpa only [card_univ, Fintype.card_fin] using
          DerivableInSize.sum hneU fun u _ => hdeg u
      have hblossom : DerivableInSize (CNF.countTwo (2 * k + 1)).toIneqs (blossomIneq k)
          ((2 * k + 1) * (2 * k * (2 * k + 3) + 1) + 1) :=
        sum_degIneq_div_two k ▸ hsum.div 2 two_pos (two_dvd_sum_degIneq_coeff k)
      have hcomb : DerivableInSize (CNF.countTwo (2 * k + 1)).toIneqs
          (2 • blossomIneq k + ∑ u : Fin (2 * k + 1), (CNF.atLeastOneClause u).toIneq)
          ((2 * k + 1) * (2 * k * (2 * k + 3) + 1) + 1 + 1 + (2 * k + 1) * (1 + 1)) := by
        simpa only [card_univ, Fintype.card_fin] using
          (hblossom.smul 2 two_pos).add_sum univ fun u _ =>
            DerivableInSize.hyp (CNF.toIneq_mem_toIneqs (CNF.mem_countTwo.2 (Or.inl ⟨u, rfl⟩)))
      rw [two_smul_blossom_add_sum_atLeastOne k] at hcomb
      refine hcomb.mono ?_
      nlinarith [sq_nonneg k]
    · set r : ℕ := Nat.clog 2 (2 * k - 1)
      have hdeg : ∀ J ∈ degreeOneMatchingSys (2 * k + 1),
          InCGRound (CNF.countTwo (2 * k + 1)).toIneqs r J := by
        rintro _ ⟨u, rfl⟩
        have hcl := (inCGRound_cliqueIneq_clog (n := 2 * k)).1
        exact (relabel_cliqueIneq_starEdge u ▸ hcl.relabel (starEdge u)).mono_set
          (relabel_edgeCliqueSys_subset_countTwo u)
      have hblossom : InCGRound (CNF.countTwo (2 * k + 1)).toIneqs (r + 1) (blossomIneq k) :=
        InCGRound.trans hdeg (edmonds_blossom_cgRank_exact_one hk1).1
      have hatLeast : InCGRound (CNF.countTwo (2 * k + 1)).toIneqs (r + 1)
          (∑ u : Fin (2 * k + 1), (CNF.atLeastOneClause u).toIneq) :=
        InCGRound.sum univ _ fun u _ =>
          (InCGRound.hyp (CNF.toIneq_mem_toIneqs (CNF.mem_countTwo.2 (Or.inl ⟨u, rfl⟩)))
            ).mono_round (Nat.zero_le _)
      exact two_smul_blossom_add_sum_atLeastOne k ▸ (hblossom.smul 2).add hatLeast
    · intro h0
      have hinv := inCGRound_zero_mul_bound_le_sum (D := (2 * k : ℤ)) (by omega) ?_ h0
      · simp only [Ineq.bound_contra, mul_one, Ineq.coeff_contra, FunLike.coe_zero, Pi.zero_apply,
          sum_const_zero] at hinv
        omega
      · rintro E ⟨c, hc, rfl⟩
        rcases CNF.mem_countTwo.1 hc with ⟨u, rfl⟩ | ⟨u, v, w, hvw, huv, huw, rfl⟩
        · rw [toIneq_atLeastOneClause u]
          change (2 * k : ℤ) * 1 ≤ _
          simp only [sum_apply, coeff_incidentSum_apply, sum_incident_eq_two_mul_k, mul_one,
            le_refl]
        · rw [toIneq_atMostOneClause hvw.ne huv huw, sum_coeff_pair]
          simp only [Ineq.bound_add, Ineq.bound_contra, Ineq.bound_leOne]
          omega

end Cslib.Logic.PL.CuttingPlanes
