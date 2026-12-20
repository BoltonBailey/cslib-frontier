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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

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

private theorem inCGRound_zero_mul_bound_le_lhs_true {V : Type*} {Γ : Set (Ineq V)}
    {D : ℤ} (hD : 1 ≤ D) (hΓ : ∀ E ∈ Γ, D * E.bound ≤ E.lhs fun _ => true)
    {I : Ineq V} (hI : InCGRound Γ 0 I) :
    D * I.bound ≤ I.lhs fun _ => true := by
  generalize hr : 0 = r at hI
  induction hI with
  | hyp hE => exact hΓ _ hE
  | nonneg v => simp
  | leOne v =>
    simp only [Ineq.bound_leOne, Ineq.lhs_leOne, Bool.toInt_true]
    omega
  | zero => simp
  | weaken _ hb _ ih =>
    rw [Ineq.lhs_eq_finsuppSum] at ih ⊢
    exact (mul_le_mul_of_nonneg_left hb (by omega)).trans (ih hr)
  | smul c _ ih =>
    simp only [Ineq.bound_nsmul, Ineq.lhs_nsmul, nsmul_eq_mul]
    nlinarith [ih hr]
  | add _ _ ih1 ih2 =>
    simp only [Ineq.bound_add, Ineq.lhs_add]
    linarith [ih1 hr, ih2 hr]
  | lift _ | div _ _ _ _ => cases hr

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
    exact Finset.sum_congr rfl fun v _ => by cases a v <;> simp
  · simp only [forbidIneq, Ineq.bound_add, Ineq.bound_contra, Ineq.bound_sum, Finset.card_filter,
      Nat.cast_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by cases a v <;> simp

private theorem forbidIneq_lhs_self {V : Type*} (S : Finset V) (a : V → Bool) :
    (forbidIneq S a).lhs a = (forbidIneq S a).bound - 1 := by
  rw [forbidIneq_eq]
  have hlit (v : V) :
      (if a v then Ineq.leOne v else Ineq.nonneg v).lhs a =
        (if a v then Ineq.leOne v else Ineq.nonneg v).bound := by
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
  let M : ℕ := (univ.sup fun v : V => (E.coeff v).natAbs) + (E.bound - E.lhs a).toNat
  let s : V → ℤ := fun v => if a v then -1 else 1
  let L : V → Ineq V := fun v => if a v then Ineq.leOne v else Ineq.nonneg v
  let k : V → ℕ := fun v => ((M : ℤ) - E.coeff v * s v).toNat
  have hk (v : V) : (k v : ℤ) = M - E.coeff v * s v := by
    have hsup : (E.coeff v).natAbs ≤ univ.sup fun u : V => (E.coeff u).natAbs :=
      Finset.le_sup (f := fun u : V => (E.coeff u).natAbs) (mem_univ v)
    refine Int.toNat_of_nonneg ?_
    cases h : a v <;> simp only [s, h, Bool.false_eq_true, ↓reduceIte, M] <;> omega
  let J : Ineq V := E + ∑ v : V, k v • L v
  have hJ0 : InCGRound Γ 0 J :=
    (InCGRound.hyp hE).add <| InCGRound.sum univ _ fun v _ =>
      InCGRound.smul (k v) <| by
        dsimp only [L]
        split_ifs
        exacts [.leOne v, .nonneg v]
  have hLcoeff (u : V) : (L u).coeff = Finsupp.single u (s u) := by
    cases h : a u <;> simp [L, s, h]
  have hcoeff : J.coeff = (M : ℤ) • (forbidIneq univ a).coeff := by
    ext v
    simp only [J, forbidIneq, Ineq.coeff_add, Ineq.coeff_sum, Ineq.coeff_nsmul, hLcoeff,
      add_apply, sum_apply, smul_apply, Finsupp.single_apply, nsmul_eq_mul, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte, hk v]
    cases h : a v <;> simp only [s, h, Bool.false_eq_true, ↓reduceIte] <;> ring
  have hLlhs (v : V) : (L v).lhs a = (L v).bound := by
    cases h : a v <;> simp [L, h]
  have hlhsJ : J.lhs a = E.lhs a + ∑ v : V, (k v : ℤ) * (L v).bound := by
    simp only [J, Ineq.lhs_add, Ineq.lhs_sum, Ineq.lhs_nsmul, hLlhs]
  have hboundJ : J.bound = E.bound + ∑ v : V, (k v : ℤ) * (L v).bound := by
    simp only [J, Ineq.bound_add, Ineq.bound_sum, Ineq.bound_nsmul, nsmul_eq_mul]
  have hJM : J.lhs a = (M : ℤ) * ((forbidIneq univ a).bound - 1) := by
    rw [Ineq.lhs_of_coeff_eq_smul a hcoeff, forbidIneq_lhs_self]
  have hEM : E.bound - E.lhs a ≤ M := by
    dsimp only [M]
    omega
  have hdiv : J.div M = forbidIneq univ a :=
    Ineq.div_eq_of hcoeff (by linarith) (by linarith)
  have hMpos : 0 < M := by
    dsimp only [M]
    omega
  exact hdiv ▸ hJ0.div M hMpos fun v => by
    rw [hcoeff, smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

private theorem inCGRound_forbidIneq_of_insert {V : Type*} [DecidableEq V] {Γ : Set (Ineq V)}
    {r : ℕ} {S : Finset V} {u : V} (hu : u ∉ S) {a : V → Bool}
    (h0 : InCGRound Γ r (forbidIneq (insert u S) (Function.update a u false)))
    (h1 : InCGRound Γ r (forbidIneq (insert u S) (Function.update a u true))) :
    InCGRound Γ (r + 1) (forbidIneq S a) := by
  have hI (b : Bool) : forbidIneq (insert u S) (Function.update a u b) =
      (if b then Ineq.leOne u else Ineq.nonneg u) + forbidIneq S a := by
    rw [forbidIneq_eq, forbidIneq_eq, sum_insert hu, Function.update_self, add_left_comm]
    congr 2
    exact Finset.sum_congr rfl fun v hv => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hu)]
  have hsum : forbidIneq (insert u S) (Function.update a u false) +
      forbidIneq (insert u S) (Function.update a u true) = 2 • forbidIneq S a - Ineq.contra := by
    rw [hI false, hI true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [add_add_add_comm, Ineq.nonneg_add_leOne u, ← two_nsmul, add_comm, ← sub_eq_add_neg]
  have hcoeff : (2 • forbidIneq S a - Ineq.contra).coeff =
      ((2 : ℕ) : ℤ) • (forbidIneq S a).coeff := by
    simp [two_smul]
  have hdiv : (2 • forbidIneq S a - Ineq.contra).div 2 = forbidIneq S a := by
    refine Ineq.div_eq_of hcoeff ?_ ?_ <;>
    · simp only [Ineq.bound_sub, Ineq.bound_nsmul, Ineq.bound_contra, nsmul_eq_mul]
      omega
  exact hdiv ▸ (hsum ▸ h0.add h1).div 2 two_pos fun v => by
    rw [hcoeff, smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

private theorem inCGRound_forbidIneq_subset {V : Type*} [DecidableEq V] {Γ : Set (Ineq V)}
    {S : Finset V} {a₀ : V → Bool} :
    ∀ {r : ℕ} (D : Finset V), Disjoint S D →
      (∀ b : V → Bool, (∀ v ∈ S, b v = a₀ v) → InCGRound Γ r (forbidIneq (S ∪ D) b)) →
      ∀ b : V → Bool, (∀ v ∈ S, b v = a₀ v) → InCGRound Γ (r + D.card) (forbidIneq S b) := by
  intro r D
  induction D using Finset.induction_on generalizing r with
  | empty =>
    intro _ hT b hb
    simpa only [union_empty, card_empty, Nat.add_zero] using hT b hb
  | @insert u D hu ih =>
    intro hdisj hT b hb
    have huS : u ∉ S := Finset.disjoint_right.1 hdisj (mem_insert_self u D)
    have hstep (c : V → Bool) (hc : ∀ v ∈ S, c v = a₀ v) :
        InCGRound Γ (r + 1) (forbidIneq (S ∪ D) c) := by
      have huSD : u ∉ S ∪ D := by simp [huS, hu]
      refine inCGRound_forbidIneq_of_insert huSD ?_ ?_ <;>
      · rw [← union_insert]
        exact hT _ fun v hv => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hv huS), hc v hv]
    have hres := ih (hdisj.mono_right (subset_insert u D)) hstep b hb
    rw [card_insert_of_notMem hu]
    rwa [show r + 1 + D.card = r + (D.card + 1) by omega] at hres

/-- **Bockmayr–Eisenbrand–Hartmann–Schulz `|V|`-Round Completeness**
([BockmayrEisenbrandHartmannSchulz1999]): every `{0, 1}`-unsatisfiable system `Γ : Set (Ineq V)`
derives `Ineq.contra` in round `Fintype.card V`. -/
theorem InCGRound.contra_of_unsat {V : Type*} [Fintype V] {Γ : Set (Ineq V)}
    (hunsat : ¬ ∃ σ : V → Bool, ∀ E ∈ Γ, E.Holds σ) :
    InCGRound Γ (Fintype.card V) Ineq.contra := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hne
  · have hfail : ∃ E ∈ Γ, ¬ E.Holds isEmptyElim := by
      have := not_exists.1 hunsat isEmptyElim
      push Not at this
      exact this
    obtain ⟨E, hE, hEn⟩ := hfail
    have hb : 1 ≤ E.bound := by
      have hlhs : E.lhs isEmptyElim = 0 := by simp [Ineq.lhs_eq_sum]
      rw [Ineq.Holds, hlhs] at hEn
      omega
    have hcontra : (⟨E.coeff, 1⟩ : Ineq V) = Ineq.contra :=
      Ineq.ext (Finsupp.ext fun v => isEmptyElim v) rfl
    rw [Fintype.card_eq_zero, ← hcontra]
    exact (InCGRound.hyp hE).weaken 1 hb
  · obtain ⟨v₀⟩ := hne
    have hround1 (b : V → Bool) : InCGRound Γ 1 (forbidIneq univ b) :=
      inCGRound_one_forbidIneq_univ <| by
        have := not_exists.1 hunsat b
        push Not at this
        exact this
    have hconst (c : Bool) : InCGRound Γ (Fintype.card V) (forbidIneq {v₀} fun _ => c) := by
      have h := inCGRound_forbidIneq_subset (S := {v₀}) (a₀ := fun _ => c) (univ \ {v₀})
        disjoint_sdiff
        (fun b _ => union_sdiff_of_subset (subset_univ ({v₀} : Finset V)) ▸ hround1 b)
        (fun _ => c) fun _ _ => rfl
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_singleton] at h
      rwa [show 1 + (Fintype.card V - 1) = Fintype.card V by omega] at h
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
    have hf' : (v, false) ∈ c.toFinset.erase (v, true) := mem_erase.2 ⟨by simp, hf⟩
    have hsplit : c.toIneq =
        ∑ l ∈ (c.toFinset.erase (v, true)).erase (v, false), l.toIneq := by
      rw [Clause.toIneq, ← add_sum_erase _ _ ht, ← add_sum_erase _ _ hf',
        Literal.toIneq_true, Literal.toIneq_false, ← add_assoc, ← add_assoc,
        add_assoc Ineq.contra, Ineq.nonneg_add_leOne, add_neg_cancel, zero_add]
    refine (hsplit ▸ InCGRound.sum _ _ fun l _ => ?_).mono_round (Nat.zero_le _)
    rcases l with ⟨w, b⟩
    cases b
    exacts [.leOne w, .nonneg w]
  · let S : Finset V := c.toFinset.image Prod.fst
    let a₀ : V → Bool := fun v => decide ((v, false) ∈ c.toFinset)
    have htoFinset : c.toFinset = S.image fun v => (v, !a₀ v) := by
      ext ⟨v, b⟩
      simp only [mem_image, S, a₀, Prod.exists, Prod.mk.injEq]
      cases b <;> constructor
      · exact fun h => ⟨v, ⟨v, false, h, rfl⟩, rfl, by simp [h]⟩
      · rintro ⟨_, -, rfl, h⟩
        simpa using h
      · exact fun h => ⟨v, ⟨v, true, h, rfl⟩, rfl,
          by simp [show (v, false) ∉ c.toFinset from fun hf => htaut ⟨v, h, hf⟩]⟩
      · rintro ⟨_, ⟨u, p, hp, rfl⟩, rfl, h⟩
        cases p <;> simp_all
    have hinj : Function.Injective (fun v : V => (v, !a₀ v)) := fun _ _ h => congrArg Prod.fst h
    have hwidth : c.width = S.card := by
      rw [Clause.width, htoFinset, card_image_of_injective _ hinj]
    have htoIneq : c.toIneq = forbidIneq S a₀ := by
      rw [Clause.toIneq, forbidIneq_eq, htoFinset, sum_image fun _ _ _ _ h => hinj h]
      congr 1
      exact Finset.sum_congr rfl fun v _ => by cases a₀ v <;> simp [Literal.toIneq]
    rcases S.eq_empty_or_nonempty with hS | hS
    · have hnil : c = [] := Clause.eq_nil_of_width_eq_zero (by rw [hwidth, hS, card_empty])
      have hunsat : ¬ ∃ σ : V → Bool, ∀ E ∈ Γ, E.Holds σ := fun ⟨σ, hσ⟩ => by
        simpa [hnil] using hc σ hσ
      rw [hwidth, hS, card_empty, hnil, Clause.toIneq_nil, Nat.sub_zero,
        min_eq_left (Nat.le_succ _)]
      exact InCGRound.contra_of_unsat hunsat
    · have hround1 (b : V → Bool) (hb : ∀ v ∈ S, b v = a₀ v) :
          InCGRound Γ 1 (forbidIneq univ b) := by
        refine inCGRound_one_forbidIneq_univ ?_
        by_contra h
        push Not at h
        obtain ⟨l, hl, hlb⟩ := (Clause.eval_eq_true_iff b c).1 (hc b h)
        obtain ⟨v, hvS, rfl⟩ := mem_image.1 (htoFinset ▸ List.mem_toFinset.2 hl)
        cases hbv : a₀ v <;> simp [hb v hvS, hbv] at hlb
      have hsub := inCGRound_forbidIneq_subset (S := S) (a₀ := a₀) (univ \ S) disjoint_sdiff
        (fun b hb => union_sdiff_of_subset (subset_univ S) ▸ hround1 b hb) a₀ fun _ _ => rfl
      have hScard_pos : 1 ≤ S.card := card_pos.2 hS
      have hScard_le : S.card ≤ Fintype.card V := card_le_univ S
      have hround : 1 + (Fintype.card V - S.card) =
          min (Fintype.card V) (Fintype.card V + 1 - c.width) := by
        rw [hwidth]
        omega
      rw [card_sdiff_of_subset (subset_univ S), card_univ, ← htoIneq, hround] at hsub
      exact hsub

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
    rcases (by omega : S.card = 1 ∨ S.card = 2) with hc1 | hc2
    · obtain ⟨i, rfl⟩ := card_eq_one.1 hc1
      exact (show subCliqueIneq {i} = Ineq.leOne i by ext <;> simp [subCliqueIneq]) ▸ .leOne i
    · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hc2
      exact (show subCliqueIneq {i, j} = Ineq.contra + (Ineq.leOne i + Ineq.leOne j) by
        ext <;> simp [subCliqueIneq, sum_pair hij]) ▸ .hyp ⟨i, j, hij, rfl⟩
  | succ r ih =>
    intro S h1 h2
    by_cases hsmall : S.card ≤ 2 ^ r + 1
    · exact (ih S h1 hsmall).lift
    · set k : ℕ := 2 ^ r + 1
      set m : ℕ := S.card
      have hkm : k < m := by omega
      have hm2k : m < 2 * k := by
        rw [pow_succ'] at h2
        omega
      set P : Finset (Finset (Fin n)) := S.powersetCard k
      have hsum_round : InCGRound (edgeCliqueSys n) r (∑ T ∈ P, subCliqueIneq T) :=
        InCGRound.sum P _ fun T hT => by
          have hTc := (mem_powersetCard.1 hT).2
          exact ih T (by omega) (by omega)
      set c : ℕ := (m - 1).choose (k - 1)
      have hcoeff : (∑ T ∈ P, subCliqueIneq T).coeff = (c : ℤ) • (subCliqueIneq S).coeff := by
        ext v
        simp only [Ineq.coeff_sum, sum_apply, coeff_subCliqueIneq, smul_apply, smul_eq_mul]
        by_cases hv : v ∈ S
        · have hcard : (P.filter ({v} ⊆ ·)).card = c := by
            simpa only [P, card_singleton] using
              Finset.card_filter_powersetCard_subset {v} S k (singleton_subset_iff.2 hv)
                (by
                  simp only [card_singleton]
                  omega)
          simp only [hv, ↓reduceIte, ← singleton_subset_iff, Finset.sum_ite, sum_const,
            nsmul_eq_mul, mul_zero, add_zero, hcard]
        · simp only [hv, ↓reduceIte, mul_zero]
          exact Finset.sum_eq_zero fun T hT => by
            simp [show v ∉ T from fun h => hv ((mem_powersetCard.1 hT).1 h)]
      have hbound : (∑ T ∈ P, subCliqueIneq T).bound = -(m.choose k : ℤ) := by
        simp [subCliqueIneq, P, card_powersetCard, m]
      have habs : m * c = m.choose k * k := by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m),
          Nat.sub_add_cancel (by omega : 1 ≤ k)] using Nat.add_one_mul_choose_eq (m - 1) (k - 1)
      have hcpos : 0 < c := Nat.choose_pos (by omega)
      have hch : c ≤ m.choose k ∧ m.choose k < 2 * c := ⟨by nlinarith, by nlinarith⟩
      have hdiv : (∑ T ∈ P, subCliqueIneq T).div c = subCliqueIneq S := by
        refine Ineq.div_eq_of hcoeff ?_ ?_ <;>
        · rw [hbound]
          simp only [subCliqueIneq]
          omega
      exact hdiv ▸ hsum_round.div c hcpos fun v => by
        rw [hcoeff, smul_apply, smul_eq_mul]
        exact dvd_mul_right _ _

private theorem edgeCliqueSys_holds_false {n : ℕ} {E : Ineq (Fin n)} (hE : E ∈ edgeCliqueSys n) :
    E.Holds (fun _ => false) := by
  obtain ⟨i, j, -, rfl⟩ := hE
  simp [Ineq.Holds, Ineq.lhs_eq_sum]

private theorem edgeCliqueSys_holds_single {n : ℕ} (i₀ : Fin n) {E : Ineq (Fin n)}
    (hE : E ∈ edgeCliqueSys n) : E.Holds (fun i => decide (i = i₀)) := by
  obtain ⟨i, j, hij, rfl⟩ := hE
  simp only [Ineq.Holds, Ineq.lhs_add, Ineq.lhs_contra, Ineq.lhs_leOne, Ineq.bound_add,
    Ineq.bound_contra, Ineq.bound_leOne]
  by_cases hi : i = i₀
  · subst hi
    simp [hij.symm]
  · by_cases hj : j = i₀ <;> simp [hi, hj]

private theorem inCGRound_edgeCliqueSys_invariant {n r : ℕ} {I : Ineq (Fin n)}
    (h : InCGRound (edgeCliqueSys n) r I) :
    ((2 ^ r + 1 : ℕ) : ℤ) * I.bound ≤ I.lhs fun _ => true := by
  have hbound_nonpos {r' : ℕ} {J : Ineq (Fin n)} (hJ : InCGRound (edgeCliqueSys n) r' J) :
      J.bound ≤ 0 := by
    have hh := hJ.holds fun _ hE => edgeCliqueSys_holds_false hE
    rw [Ineq.Holds, Ineq.lhs_eq_sum] at hh
    simpa using hh
  induction h with
  | hyp hE =>
    obtain ⟨i, j, -, rfl⟩ := hE
    simp
  | nonneg v | leOne v | zero => simp
  | @lift r₀ I₀ h₀ ih =>
    have hpow : ((2 ^ r₀ + 1 : ℕ) : ℤ) ≤ ((2 ^ (r₀ + 1) + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.pow_le_pow_right two_pos (Nat.le_succ r₀)) 1
    exact (mul_le_mul_of_nonpos_right hpow (hbound_nonpos h₀)).trans ih
  | @weaken r₀ _ b hb _ ih =>
    rw [Ineq.lhs_eq_finsuppSum] at ih ⊢
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans ih
  | smul c _ ih =>
    simp only [Ineq.bound_nsmul, Ineq.lhs_nsmul, nsmul_eq_mul]
    nlinarith
  | add _ _ ih1 ih2 =>
    simp only [Ineq.bound_add, Ineq.lhs_add]
    linarith
  | @div r₀ I₀ c hc hdvd h₀ ih =>
    set b' : ℤ := (I₀.div c).bound
    set S' : ℤ := (I₀.div c).lhs fun _ => true
    have hdiv_r : InCGRound (edgeCliqueSys n) (r₀ + 1) (I₀.div c) := h₀.div c hc hdvd
    have hb'0 : b' ≤ 0 := hbound_nonpos hdiv_r
    by_cases hzero : b' = 0
    · rw [hzero, mul_zero, show S' = ∑ i : Fin n, (I₀.div c).coeff i by simp [S', Ineq.lhs_eq_sum]]
      refine Finset.sum_nonneg fun i _ => ?_
      have hh := hdiv_r.holds fun _ hE => edgeCliqueSys_holds_single i hE
      rw [Ineq.Holds, Ineq.lhs_eq_sum,
        Finset.sum_eq_single i (fun _ _ h => by simp [h]) (by simp),
        show (I₀.div c).bound = 0 from hzero] at hh
      simpa using hh
    · have hb'neg : b' ≤ -1 := by omega
      have hsum_mul : I₀.lhs (fun _ => true) = (c : ℤ) * S' :=
        Ineq.lhs_of_coeff_eq_smul _ (Ineq.smul_coeff_div hdvd).symm
      have hstrict : (c : ℤ) * (b' - 1) < I₀.bound := by
        have hnot : ¬ (I₀.div c).bound ≤ b' - 1 := by omega
        rwa [Ineq.bound_div_le_iff hc, not_le] at hnot
      have h1 := mul_lt_mul_of_pos_left hstrict (by positivity : (0 : ℤ) < ((2 ^ r₀ + 1 : ℕ) : ℤ))
      have hlt : ((2 ^ r₀ + 1 : ℕ) : ℤ) * (b' - 1) < S' :=
        lt_of_mul_lt_mul_left
          (by linarith : (c : ℤ) * (((2 ^ r₀ + 1 : ℕ) : ℤ) * (b' - 1)) < (c : ℤ) * S')
          (Int.natCast_nonneg c)
      have hle : ((2 ^ r₀ + 1 : ℕ) : ℤ) * (b' - 1) + 1 ≤ S' := Int.add_one_le_iff.2 hlt
      push_cast [pow_succ] at hle ⊢
      nlinarith [show (0 : ℤ) ≤ 2 ^ r₀ by positivity]

/-- **Chvátal Exact `K_n` Clique Rank Characterization (`iff`)** ([Chvatal1973]): for all `n r : ℕ`,
`InCGRound (edgeCliqueSys n) r (cliqueIneq n) ↔ n ≤ 2 ^ r + 1`. -/
theorem inCGRound_cliqueIneq_iff {n r : ℕ} :
    InCGRound (edgeCliqueSys n) r (cliqueIneq n) ↔ n ≤ 2 ^ r + 1 := by
  constructor
  · intro h
    have hinv := inCGRound_edgeCliqueSys_invariant h
    simp only [cliqueIneq, Ineq.lhs_eq_sum, sum_apply, Finsupp.single_apply, Finset.sum_ite_eq,
      mem_univ, ↓reduceIte, Bool.toInt_true, mul_one, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_neg] at hinv
    omega
  · intro hle
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : (⟨0, -1⟩ : Ineq (Fin 0)) = cliqueIneq 0 :=
        Ineq.ext (Finsupp.ext fun v => v.elim0) rfl
      exact h0 ▸ (InCGRound.zero.weaken (-1) (by decide)).mono_round (Nat.zero_le r)
    · exact inCGRound_subCliqueIneq r univ
        (by simpa using Nat.succ_le_of_lt hn) (by simpa using hle)

/-- Exact Chvátal–Gomory rank `Nat.clog 2 (n - 1)` of `cliqueIneq n` over `edgeCliqueSys n`. -/
theorem inCGRound_cliqueIneq_clog {n : ℕ} :
    InCGRound (edgeCliqueSys n) (Nat.clog 2 (n - 1)) (cliqueIneq n) ∧
      ∀ r < Nat.clog 2 (n - 1), ¬ InCGRound (edgeCliqueSys n) r (cliqueIneq n) := by
  have hiff (r : ℕ) : n ≤ 2 ^ r + 1 ↔ Nat.clog 2 (n - 1) ≤ r :=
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
  · have hhole (j : Fin n) : InCGRound (CNF.pigeonhole m n).toIneqs r (holeSum univ j) := by
      have hrel : (cliqueIneq m).relabel (fun i => (i, j)) = holeSum univ j :=
        Ineq.ext (by
          simp only [Ineq.coeff_relabel, cliqueIneq, holeSum, Finsupp.mapDomain_finsetSum,
            Finsupp.mapDomain_single]) rfl
      refine hrel ▸ (inCGRound_cliqueIneq_clog.1.relabel fun i => (i, j)).mono_set ?_
      rintro _ ⟨_, ⟨i, i', hii', rfl⟩, rfl⟩
      simpa only [Ineq.relabel_add, Ineq.relabel_contra, Ineq.relabel_leOne] using
        mem_toIneqs_pigeonhole hii' j
    have hpig (i : Fin m) :
        InCGRound (CNF.pigeonhole m n).toIneqs r (Ineq.contra + ∑ j : Fin n, Ineq.nonneg (i, j)) :=
      CNF.toIneq_pigeonClause i ▸
        (InCGRound.hyp (CNF.toIneq_mem_toIneqs (CNF.mem_pigeonhole.2 (Or.inl ⟨i, rfl⟩)))
          ).mono_round (Nat.zero_le r)
    have hsum := (InCGRound.sum univ _ fun i _ => hpig i).add
      (InCGRound.sum univ _ fun j _ => hhole j)
    have hbound : 1 ≤ ((∑ i : Fin m, (Ineq.contra + ∑ j : Fin n, Ineq.nonneg (i, j))) +
        ∑ j : Fin n, holeSum univ j).bound := by
      simp only [Ineq.bound_add, Ineq.bound_sum, Ineq.bound_contra, Ineq.bound_nonneg,
        holeSum, sum_const_zero, add_zero, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, mul_neg]
      omega
    have hcontra : (⟨((∑ i : Fin m, (Ineq.contra + ∑ j : Fin n, Ineq.nonneg (i, j))) +
        ∑ j : Fin n, holeSum univ j).coeff, 1⟩ : Ineq (Fin m × Fin n)) = Ineq.contra :=
      Ineq.ext (coeff_pigeonhole_sum m n) rfl
    exact hcontra ▸ hsum.weaken 1 hbound
  · intro hn2 h0
    have hinv := inCGRound_zero_mul_bound_le_lhs_true (D := (n : ℤ)) (by omega) ?_ h0
    · simp only [Ineq.bound_contra, Ineq.lhs_contra] at hinv
      omega
    · rintro _ ⟨c, hc, rfl⟩
      rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
      · simp [CNF.toIneq_pigeonClause]
      · simp only [CNF.toIneq_holeClause hii'.ne j, Ineq.bound_add, Ineq.bound_contra,
          Ineq.bound_leOne, Ineq.lhs_add, Ineq.lhs_contra, Ineq.lhs_leOne, Bool.toInt_true]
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
  · split_ifs <;> simp
  · intro e' _ he'
    split_ifs <;> simp [he']
  · simp

private theorem sum_incident_edge_int {m : ℕ} (e : CountEdge m) (c : ℤ) :
    (∑ u : Fin m, if e.fst = u ∨ e.snd = u then c else 0) = 2 * c := by
  have hsplit (u : Fin m) :
      (if e.fst = u ∨ e.snd = u then c else 0) =
        (if e.fst = u then c else 0) + (if e.snd = u then c else 0) := by
    have hne := e.property.ne
    split_ifs <;> simp_all
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, ↓reduceIte, two_mul]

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
    exacts [Or.inl h1.symm, Or.inr h1.symm]
  · rintro (h | h)
    · have hne : e.snd ≠ u := h ▸ e.property.ne'
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
      exact ⟨i, (countEdgeOfNe_eq_edge_iff _ e).2 (Or.inl ⟨h.symm, hi⟩)⟩
    · have hne : e.fst ≠ u := h ▸ e.property.ne
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
      exact ⟨i, (countEdgeOfNe_eq_edge_iff _ e).2 (Or.inr ⟨h.symm, hi⟩)⟩

private theorem relabel_cliqueIneq_starEdge {k : ℕ} (u : Fin (2 * k + 1)) :
    (cliqueIneq (2 * k)).relabel (starEdge u) = degIneq u := by
  have himg : univ.image (starEdge u) =
      univ.filter fun e : CountEdge (2 * k + 1) => e.fst = u ∨ e.snd = u := by
    ext e
    simp [mem_range_starEdge_iff]
  refine Ineq.ext ?_ rfl
  simp only [Ineq.coeff_relabel, cliqueIneq, degIneq, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single, ← Finset.sum_filter, ← himg]
  rw [Finset.sum_image fun _ _ _ _ h => starEdge_injective u h]

private theorem card_countEdge_odd (k : ℕ) :
    Fintype.card (CountEdge (2 * k + 1)) = k * (2 * k + 1) := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel,
    show (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) by ring, Nat.mul_div_cancel_left _ two_pos]

private theorem sum_degIneq_coeff (k : ℕ) :
    (∑ u : Fin (2 * k + 1), degIneq u).coeff = (2 : ℤ) • (blossomIneq k).coeff := by
  ext e
  simp only [Ineq.coeff_sum, degIneq, blossomIneq, sum_apply, smul_apply, smul_eq_mul,
    coeff_incidentSum_apply, sum_incident_edge_int]
  simp [Finsupp.single_apply]

private theorem sum_degIneq_div_two (k : ℕ) :
    (∑ u : Fin (2 * k + 1), degIneq u).div 2 = blossomIneq k := by
  refine Ineq.div_eq_of (sum_degIneq_coeff k) ?_ ?_
  · simp only [Ineq.bound_sum, degIneq, blossomIneq, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    omega
  · simp [degIneq, blossomIneq]

private theorem two_dvd_sum_degIneq_coeff (k : ℕ) (e : CountEdge (2 * k + 1)) :
    ((2 : ℕ) : ℤ) ∣ (∑ u : Fin (2 * k + 1), degIneq u).coeff e := by
  rw [sum_degIneq_coeff k, smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

/-- **Edmonds (1965) / Chvátal (1973) Exact Rank-`1` Odd-Clique Blossom Theorem** (`k ≥ 1`). -/
theorem edmonds_blossom_cgRank_exact_one {k : ℕ} (hk : 1 ≤ k) :
    InCGRound (degreeOneMatchingSys (2 * k + 1)) 1 (blossomIneq k) ∧
      ¬ InCGRound (degreeOneMatchingSys (2 * k + 1)) 0 (blossomIneq k) := by
  refine ⟨sum_degIneq_div_two k ▸
    (InCGRound.sum (Γ := degreeOneMatchingSys (2 * k + 1)) univ degIneq fun u _ =>
      .hyp ⟨u, rfl⟩).div 2 two_pos (two_dvd_sum_degIneq_coeff k),
    fun h0 => ?_⟩
  have hinv := inCGRound_zero_mul_bound_le_lhs_true (D := (2 * k : ℤ)) (by omega) ?_ h0
  · simp only [blossomIneq, Ineq.lhs_eq_sum, sum_apply, Finsupp.single_apply, Finset.sum_ite_eq,
      mem_univ, ↓reduceIte, Bool.toInt_true, mul_one, sum_const, card_univ, card_countEdge_odd,
      nsmul_eq_mul] at hinv
    push_cast at hinv
    nlinarith
  · rintro _ ⟨u, rfl⟩
    change (2 * k : ℤ) * (degIneq u).bound ≤ (degIneq u).lhs fun _ => true
    rw [← relabel_cliqueIneq_starEdge, Ineq.lhs_relabel]
    simp [Ineq.lhs_eq_sum, cliqueIneq, Finsupp.single_apply]

private theorem derivableInSize_subCliqueIneq {n : ℕ} {P : Finset (Fin n)} (hP : P.Nonempty) :
    DerivableInSize (edgeCliqueSys n) (subCliqueIneq P) (#P * (#P + 3)) := by
  induction hP using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact (show subCliqueIneq {a} = Ineq.leOne a by ext <;> simp [subCliqueIneq]) ▸
      (DerivableInSize.leOne a).mono (by simp)
  | cons a P ha hP ih =>
    have hd := ((ih.smul #P hP.card_pos).add_sum P fun i hi =>
      .hyp ⟨i, a, ne_of_mem_of_not_mem hi ha, rfl⟩).add (DerivableInSize.leOne a)
    have hcoeff : (#P • subCliqueIneq P +
        ∑ i ∈ P, (Ineq.contra + (Ineq.leOne i + Ineq.leOne a)) + Ineq.leOne a).coeff =
        ((#P + 1 : ℕ) : ℤ) • (subCliqueIneq (cons a P ha)).coeff := by
      simp only [subCliqueIneq, Ineq.coeff_add, Ineq.coeff_nsmul, Ineq.coeff_sum,
        Ineq.coeff_contra, Ineq.coeff_leOne, sum_add_distrib, sum_const, sum_cons]
      push_cast
      module
    have hdiv_eq : (#P • subCliqueIneq P +
        ∑ i ∈ P, (Ineq.contra + (Ineq.leOne i + Ineq.leOne a)) + Ineq.leOne a).div (#P + 1) =
        subCliqueIneq (cons a P ha) := by
      refine Ineq.div_eq_of hcoeff ?_ ?_ <;>
      · simp only [Ineq.bound_add, Ineq.bound_nsmul, Ineq.bound_sum, Ineq.bound_contra,
          Ineq.bound_leOne, subCliqueIneq, sum_const, nsmul_eq_mul]
        omega
    have hdiv := hdiv_eq ▸ hd.div (#P + 1) (Nat.succ_pos _) fun v => by
      rw [hcoeff, smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
    exact hdiv.mono (le_of_eq (by
      rw [card_cons]
      ring))

private theorem toIneq_atMostOneClause {m : ℕ} {u v w : Fin m} (hvw : v ≠ w) (huv : u ≠ v)
    (huw : u ≠ w) :
    (CNF.atMostOneClause u v w huv huw).toIneq =
      Ineq.contra + (Ineq.leOne (countEdgeOfNe u v huv) + Ineq.leOne (countEdgeOfNe u w huw)) := by
  have hne : countEdgeOfNe u v huv ≠ countEdgeOfNe u w huw := fun h =>
    ((countEdgeOfNe_eq_iff huv huw).1 h).elim (fun h => hvw h.2) (fun h => huw h.1)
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

private theorem toIneq_atLeastOneClause {k : ℕ} (u : Fin (2 * k + 1)) :
    (CNF.atLeastOneClause u).toIneq = -degIneq u := by
  have hmem : (CNF.atLeastOneClause u).toFinset =
      univ.image fun i : Fin (2 * k) => (starEdge u i, true) := by
    ext ⟨e, b⟩
    simp only [List.mem_toFinset, CNF.atLeastOneClause, List.mem_filterMap, List.mem_finRange,
      true_and, mem_image, mem_univ]
    constructor
    · rintro ⟨v, hv⟩
      split_ifs at hv with huv
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq huv.symm
      exact ⟨i, by simpa [starEdge] using hv⟩
    · rintro ⟨i, hi⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
      exact ⟨u.succAbove i, by simp [starEdge, (u.succAbove_ne i).symm]⟩
  rw [Clause.toIneq, hmem,
    Finset.sum_image (fun _ _ _ _ h => starEdge_injective u (congrArg Prod.fst h)),
    ← relabel_cliqueIneq_starEdge]
  refine Ineq.ext ?_ ?_
  · simp only [Ineq.coeff_add, Ineq.coeff_contra, zero_add, Ineq.coeff_sum, Literal.toIneq_true,
      Ineq.coeff_nonneg, Ineq.coeff_neg, Ineq.coeff_relabel, cliqueIneq,
      Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
    simp [Finsupp.single_neg, Finset.sum_neg_distrib]
  · simp [cliqueIneq]

private theorem two_smul_blossom_add_sum_atLeastOne (k : ℕ) :
    2 • blossomIneq k + ∑ u : Fin (2 * k + 1), (CNF.atLeastOneClause u).toIneq = Ineq.contra := by
  simp only [toIneq_atLeastOneClause, Finset.sum_neg_distrib]
  refine Ineq.ext ?_ ?_
  · rw [Ineq.coeff_add, Ineq.coeff_nsmul, Ineq.coeff_neg, Ineq.coeff_contra,
      ← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_ofNat, ← sum_degIneq_coeff, add_neg_cancel]
  · simp only [Ineq.bound_add, Ineq.bound_nsmul, Ineq.bound_neg, Ineq.bound_sum,
      blossomIneq, degIneq, Ineq.bound_contra, nsmul_eq_mul, sum_const, card_univ,
      Fintype.card_fin]
    omega

/-- Cubic `16 (k + 1) ^ 3`-line Cutting Planes refutation and `Nat.clog 2 (2 * k - 1) + 1`
Chvátal–Gomory rank bound for `CNF.countTwo (2 * k + 1)`. -/
theorem refutableInSize_and_cgRank_countTwo (k : ℕ) :
    RefutableInSize (CNF.countTwo (2 * k + 1)).toIneqs (16 * (k + 1) ^ 3) ∧
      InCGRound (CNF.countTwo (2 * k + 1)).toIneqs (Nat.clog 2 (2 * k - 1) + 1) Ineq.contra ∧
      (1 ≤ k → ¬ InCGRound (CNF.countTwo (2 * k + 1)).toIneqs 0 Ineq.contra) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hmem : Ineq.contra ∈ (CNF.countTwo 1).toIneqs :=
      ⟨[], (show CNF.atLeastOneClause (0 : Fin 1) = [] by decide) ▸
        CNF.mem_countTwo.2 (Or.inl ⟨0, rfl⟩), Clause.toIneq_nil⟩
    exact ⟨(DerivableInSize.hyp hmem).mono (by decide),
      (InCGRound.hyp hmem).mono_round (Nat.zero_le _), fun h => by omega⟩
  · refine ⟨?_, ?_, fun _ => ?_⟩
    · have hcl : DerivableInSize (edgeCliqueSys (2 * k)) (cliqueIneq (2 * k))
          (2 * k * (2 * k + 3)) := by
        simpa only [subCliqueIneq_univ, card_univ, Fintype.card_fin] using
          derivableInSize_subCliqueIneq (univ_nonempty_iff.2 ⟨(⟨0, by omega⟩ : Fin (2 * k))⟩)
      have hsum := DerivableInSize.sum (univ_nonempty_iff.2 ⟨(0 : Fin (2 * k + 1))⟩) fun u _ =>
        (relabel_cliqueIneq_starEdge u ▸ hcl.relabel (starEdge u)).mono_set
          (relabel_edgeCliqueSys_subset_countTwo u)
      have hblossom := sum_degIneq_div_two k ▸ hsum.div 2 two_pos (two_dvd_sum_degIneq_coeff k)
      have hcomb := two_smul_blossom_add_sum_atLeastOne k ▸
        (hblossom.smul 2 two_pos).add_sum univ fun u _ =>
          DerivableInSize.hyp (CNF.toIneq_mem_toIneqs (CNF.mem_countTwo.2 (Or.inl ⟨u, rfl⟩)))
      refine hcomb.mono ?_
      simp only [card_univ, Fintype.card_fin]
      nlinarith [sq_nonneg k]
    · have hblossom := InCGRound.trans
        (by
          rintro _ ⟨u, rfl⟩
          exact (relabel_cliqueIneq_starEdge u ▸
            (inCGRound_cliqueIneq_clog (n := 2 * k)).1.relabel (starEdge u)).mono_set
            (relabel_edgeCliqueSys_subset_countTwo u))
        (edmonds_blossom_cgRank_exact_one hk).1
      exact two_smul_blossom_add_sum_atLeastOne k ▸ (hblossom.smul 2).add <|
        InCGRound.sum univ _ fun u _ =>
          (InCGRound.hyp (CNF.toIneq_mem_toIneqs (CNF.mem_countTwo.2 (Or.inl ⟨u, rfl⟩)))
            ).mono_round (Nat.zero_le _)
    · intro h0
      have hinv := inCGRound_zero_mul_bound_le_lhs_true (D := (2 * k : ℤ)) (by omega) ?_ h0
      · simp only [Ineq.bound_contra, Ineq.lhs_contra] at hinv
        omega
      · rintro _ ⟨c, hc, rfl⟩
        rcases CNF.mem_countTwo.1 hc with ⟨u, rfl⟩ | ⟨u, v, w, hvw, huv, huw, rfl⟩
        · rw [toIneq_atLeastOneClause, ← relabel_cliqueIneq_starEdge]
          have hneg : (-((cliqueIneq (2 * k)).relabel (starEdge u))).lhs (fun _ => true) =
              -((cliqueIneq (2 * k)).relabel (starEdge u)).lhs (fun _ => true) := by
            simp [Ineq.lhs_eq_sum, Finset.sum_neg_distrib]
          rw [hneg, Ineq.lhs_relabel]
          simp [Ineq.lhs_eq_sum, cliqueIneq, Finsupp.single_apply]
        · simp only [toIneq_atMostOneClause hvw.ne huv huw, Ineq.bound_add, Ineq.bound_contra,
            Ineq.bound_leOne, Ineq.lhs_add, Ineq.lhs_contra, Ineq.lhs_leOne, Bool.toInt_true]
          omega

end Cslib.Logic.PL.CuttingPlanes
