/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.SymbolicDynamics.Entropy

import CslibFrontier.Computability.SymbolicDynamics.MarkerCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Krieger's Embedding Theorem for Mixing Shifts of Finite Type

Formalizes **Krieger's Embedding Theorem** ([Krieger 1982, Theorem 3][Krieger1982];
[Lind and Marcus, Theorem 10.1.1][LindMarcus1995]):

> Let `X` be a subshift over a finite alphabet and `Y` a mixing shift of finite type over a
> finite alphabet. Then `X` embeds properly into `Y` (via an injective, non-surjective sliding
> block code) if and only if
> `X.topEntropy < Y.topEntropy` and `X.leastPeriodCount p ≤ Y.leastPeriodCount p` for all
> `p ≥ 1`.

We also include the boundary example demonstrating why the mixing hypothesis on the target `Y`
cannot be omitted (as noted in [Béal and Perrin, Volume II, Chapter 10, §12, Theorem 12.2,
p. 503][BealPerrin1997], which omits the mixing hypothesis): the full two-shift embeds properly
into its disjoint union with an isolated fixed point (a reducible shift of finite type) with
equal topological entropy `Real.log 2` (`fullTwoShift_properlyEmbeds_reducible_equal_entropy`).

## Main results

* `Cslib.SymbolicDynamics.Subshift.properlyEmbeds_iff_of_isMixing_isSFT`: Krieger's embedding
  theorem ([Krieger 1982, Theorem 3][Krieger1982]).
* `Cslib.SymbolicDynamics.fullTwoShiftWithFixedPoint`: the reducible SFT consisting of the full
  two-shift disjoint-unioned with an isolated fixed point.
* `Cslib.SymbolicDynamics.fullTwoShift_properlyEmbeds_reducible_equal_entropy`: boundary
  counterexample showing that strict entropy necessity fails without mixing.

## References

* [M.-P. Béal and D. Perrin, *Symbolic Dynamics and Finite Automata*][BealPerrin1997]
* [W. Krieger, *On the subsystems of topological Markov chains*][Krieger1982]
* [D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*][LindMarcus1995]
-/

namespace Cslib.SymbolicDynamics

section PeriodicOrbitInjection

variable {A V : Type*}

/-- Orbit equivalence relation on two-sided sequences under integer shifts. -/
private def SameOrbit {α : Type*} (x y : ℤ → α) : Prop :=
  ∃ k : ℤ, shiftBy k x = y

private theorem sameOrbit_equivalence {α : Type*} : Equivalence (@SameOrbit α) where
  refl x := ⟨0, shiftBy_zero x⟩
  symm := fun ⟨k, hk⟩ => ⟨-k, by rw [← hk, shiftBy_shiftBy, neg_add_cancel, shiftBy_zero]⟩
  trans := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => ⟨k₂ + k₁, by rw [shiftBy_add, h₁, h₂]⟩

/-- Canonical orbit decomposition `Quotient setU × Fin q ≃ U` for a shift-invariant set of
sequences of exact least period `q ≥ 1`. -/
private theorem exists_orbit_decomp {α : Type*} {q : ℕ} (hq : 1 ≤ q)
    {U : Set (ℤ → α)} (setU : Setoid U)
    (hsetU : ∀ x y : U, setU.r x y ↔ SameOrbit x.val y.val)
    (hUsh : ∀ x k, shiftBy k x ∈ U ↔ x ∈ U)
    (hUper : ∀ x ∈ U, HasLeastPeriod x q) :
    ∃ (rep : Quotient setU → U) (e : Quotient setU × Fin q ≃ U),
      (∀ o, Quotient.mk setU (rep o) = o) ∧
      (∀ o (k : Fin q), (e (o, k)).val = shiftBy (k.val : ℤ) (rep o).val) := by
  classical
  choose rep hrep using fun o : Quotient setU => Quotient.exists_rep o
  let toU : Quotient setU × Fin q → U :=
    fun p => ⟨shiftBy (p.snd.val : ℤ) (rep p.fst).val, (hUsh _ _).mpr (rep p.fst).property⟩
  have hbij : Function.Bijective toU := by
    constructor
    · intro ⟨o₁, k₁⟩ ⟨o₂, k₂⟩ heq
      have hval : shiftBy (k₁.val : ℤ) (rep o₁).val = shiftBy (k₂.val : ℤ) (rep o₂).val :=
        congrArg Subtype.val heq
      have hsame : SameOrbit (rep o₁).val (rep o₂).val :=
        ⟨(k₁.val : ℤ) - k₂.val, by
          have := congrArg (shiftBy (-(k₂.val : ℤ))) hval
          rw [shiftBy_shiftBy, shiftBy_shiftBy, neg_add_cancel, shiftBy_zero] at this
          simpa [sub_eq_neg_add] using this⟩
      have ho : o₁ = o₂ := by
        rw [← hrep o₁, ← hrep o₂]
        exact Quotient.sound ((hsetU _ _).mpr hsame)
      subst ho
      have hlp := hUper (rep o₁).val (rep o₁).property
      have hstep : ∀ a b : Fin q, a.val < b.val →
          shiftBy (a.val : ℤ) (rep o₁).val = shiftBy (b.val : ℤ) (rep o₁).val → False := by
        intro a b hlt hab
        have hper : IsPeriodic (rep o₁).val (b.val - a.val) := by
          rw [isPeriodic_iff_shiftBy]
          refine ⟨by omega, ?_⟩
          have := congrArg (shiftBy (-(a.val : ℤ))) hab.symm
          rw [shiftBy_shiftBy, shiftBy_shiftBy, neg_add_cancel, shiftBy_zero] at this
          have hcast : -(a.val : ℤ) + b.val = ((b.val - a.val : ℕ) : ℤ) := by omega
          rwa [hcast] at this
        exact hlp.right (b.val - a.val) (by omega) (by omega) hper
      have hk : k₁ = k₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · exact hstep k₁ k₂ hlt hval
        · exact hstep k₂ k₁ hlt hval.symm
      exact Prod.ext rfl hk
    · intro x
      let o := Quotient.mk setU x
      have hrel : SameOrbit (rep o).val x.val :=
        (hsetU _ _).mp (Quotient.exact (hrep o))
      rcases hrel with ⟨k, hk⟩
      have hpos_q : (0 : ℤ) < q := Int.natCast_pos.mpr hq
      let r : ℕ := (k % (q : ℤ)).toNat
      have hr0 : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k (ne_of_gt hpos_q)
      have hrlt : r < q := by
        have := Int.emod_lt_of_pos k hpos_q
        dsimp only [r]
        omega
      refine ⟨(o, ⟨r, hrlt⟩), Subtype.ext ?_⟩
      dsimp only [toU]
      rw [← hk]
      funext i
      simp only [shiftBy_apply]
      have hdiv := Int.mul_ediv_add_emod k (q : ℤ)
      have hrZ : (r : ℤ) = k % (q : ℤ) := Int.toNat_of_nonneg hr0
      have hstep : i + k = (i + r) + (k / (q : ℤ)) * q := by linarith
      rw [hstep, isPeriodic_add_mul (hUper _ (rep o).property).left]
  exact ⟨rep, Equiv.ofBijective toU hbij, hrep, fun _ _ => rfl⟩

/-- For two finite shift-invariant sets of points of exact least period `q ≥ 1` with
`Nat.card S ≤ Nat.card S'`, there exists a shift-commuting injection `S → S'`. -/
private theorem exists_shiftComm_inj_of_leastPeriod {q : ℕ} (hq : 1 ≤ q)
    {S : Set (ℤ → A)} {S' : Set (ℤ → V)}
    (hSfin : S.Finite) (hS'fin : S'.Finite)
    (hSsh : ∀ x k, shiftBy k x ∈ S ↔ x ∈ S)
    (hS'sh : ∀ y k, shiftBy k y ∈ S' ↔ y ∈ S')
    (hSper : ∀ x ∈ S, HasLeastPeriod x q)
    (hS'per : ∀ y ∈ S', HasLeastPeriod y q)
    (hcard : Nat.card S ≤ Nat.card S') :
    ∃ g : S → S', Function.Injective g ∧
      ∀ (x : S) (k : ℤ),
        (g ⟨shiftBy k x.val, (hSsh x.val k).mpr x.property⟩).val = shiftBy k (g x).val := by
  classical
  have _ : Finite S := hSfin.to_subtype
  have _ : Finite S' := hS'fin.to_subtype
  let setoidS : Setoid S := ⟨fun x y => SameOrbit x.val y.val,
    ⟨fun x => sameOrbit_equivalence.refl x.val,
     fun h => sameOrbit_equivalence.symm h,
     fun h₁ h₂ => sameOrbit_equivalence.trans h₁ h₂⟩⟩
  let setoidS' : Setoid S' := ⟨fun x y => SameOrbit x.val y.val,
    ⟨fun x => sameOrbit_equivalence.refl x.val,
     fun h => sameOrbit_equivalence.symm h,
     fun h₁ h₂ => sameOrbit_equivalence.trans h₁ h₂⟩⟩
  let OrbS := Quotient setoidS
  let OrbS' := Quotient setoidS'
  rcases exists_orbit_decomp hq setoidS (fun _ _ => Iff.rfl) hSsh hSper with
    ⟨repS, eS, _, heS⟩
  rcases exists_orbit_decomp hq setoidS' (fun _ _ => Iff.rfl) hS'sh hS'per with
    ⟨repS', eS', _, heS'⟩
  have hcardS : Nat.card S = Nat.card OrbS * q := by
    rw [← Nat.card_congr eS, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin q), Fintype.card_fin]
  have hcardS' : Nat.card S' = Nat.card OrbS' * q := by
    rw [← Nat.card_congr eS', Nat.card_prod, Nat.card_eq_fintype_card (α := Fin q),
      Fintype.card_fin]
  have horb_le : Nat.card OrbS ≤ Nat.card OrbS' := by
    rw [hcardS, hcardS'] at hcard
    exact Nat.le_of_mul_le_mul_right hcard hq
  have _ : Finite OrbS := Quotient.finite setoidS
  have _ : Finite OrbS' := Quotient.finite setoidS'
  have _ : Fintype OrbS := Fintype.ofFinite OrbS
  have _ : Fintype OrbS' := Fintype.ofFinite OrbS'
  have hfle : Fintype.card OrbS ≤ Fintype.card OrbS' := by
    simpa [Nat.card_eq_fintype_card] using horb_le
  rcases Function.Embedding.nonempty_of_card_le hfle with ⟨fOrb⟩
  let g : S → S' := fun x =>
    let p := eS.symm x
    eS' (fOrb p.fst, p.snd)
  have hginj : Function.Injective g := by
    intro x₁ x₂ h
    have h1 := eS'.injective h
    have hfst : (eS.symm x₁).fst = (eS.symm x₂).fst := fOrb.injective (Prod.mk.inj h1).left
    have hsnd : (eS.symm x₁).snd = (eS.symm x₂).snd := (Prod.mk.inj h1).right
    exact eS.symm.injective (Prod.ext hfst hsnd)
  refine ⟨g, hginj, fun x k => ?_⟩
  let o := (eS.symm x).fst
  let r := (eS.symm x).snd
  have hx_eq : x.val = shiftBy (r.val : ℤ) (repS o).val := by
    have h := congrArg Subtype.val (eS.apply_symm_apply x)
    exact h.symm.trans (heS o r)
  have hpos_q : (0 : ℤ) < q := Int.natCast_pos.mpr hq
  let r' : ℕ := (((r.val : ℤ) + k) % (q : ℤ)).toNat
  have hr'0 : 0 ≤ ((r.val : ℤ) + k) % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hpos_q)
  have hr'lt : r' < q := by
    have := Int.emod_lt_of_pos ((r.val : ℤ) + k) hpos_q
    dsimp only [r']
    omega
  have hshift_eq : (⟨shiftBy k x.val, (hSsh x.val k).mpr x.property⟩ : S) =
      eS (o, ⟨r', hr'lt⟩) := by
    apply Subtype.ext
    change shiftBy k x.val = (eS (o, ⟨r', hr'lt⟩)).val
    rw [heS o ⟨r', hr'lt⟩, hx_eq, shiftBy_shiftBy]
    funext i
    simp only [shiftBy_apply]
    have hdiv := Int.mul_ediv_add_emod ((r.val : ℤ) + k) (q : ℤ)
    have hr'Z : (r' : ℤ) = ((r.val : ℤ) + k) % (q : ℤ) := Int.toNat_of_nonneg hr'0
    have hstep : i + (k + (r.val : ℤ)) = (i + r') + (((r.val : ℤ) + k) / (q : ℤ)) * q := by
      linarith
    rw [hstep, isPeriodic_add_mul (hSper _ (repS o).property).left]
  have hgx : (g x).val = shiftBy (r.val : ℤ) (repS' (fOrb o)).val := heS' (fOrb o) r
  have hgsh : (g ⟨shiftBy k x.val, (hSsh x.val k).mpr x.property⟩).val =
      shiftBy (r' : ℤ) (repS' (fOrb o)).val := by
    rw [hshift_eq]
    dsimp only [g]
    rw [eS.symm_apply_apply]
    exact heS' (fOrb o) ⟨r', hr'lt⟩
  rw [hgsh, hgx, shiftBy_shiftBy]
  funext i
  simp only [shiftBy_apply]
  have hdiv := Int.mul_ediv_add_emod ((r.val : ℤ) + k) (q : ℤ)
  have hr'Z : (r' : ℤ) = ((r.val : ℤ) + k) % (q : ℤ) := Int.toNat_of_nonneg hr'0
  have hstep : i + (k + (r.val : ℤ)) = (i + r') + (((r.val : ℤ) + k) / (q : ℤ)) * q := by
    linarith
  rw [hstep, isPeriodic_add_mul (hS'per _ (repS' (fOrb o)).property).left]

/-- Periodic points of `X` of exact least period strictly less than `n`. -/
private abbrev perSet (X : Subshift A) (n : ℕ) : Set (ℤ → A) :=
  {x | x ∈ X ∧ ∃ q, 1 ≤ q ∧ q < n ∧ HasLeastPeriod x q}

private theorem mem_perSet_shiftBy {X : Subshift A} {n : ℕ} {p : ℤ → A} (hp : p ∈ perSet X n)
    (k : ℤ) : shiftBy k p ∈ perSet X n :=
  ⟨(X.shiftBy_mem_iff k p).mpr hp.left, by
    rcases hp.right with ⟨q, hq1, hqn, hlp⟩
    exact ⟨q, hq1, hqn, (hasLeastPeriod_shiftBy_iff k p q).mpr hlp⟩⟩

private theorem hasLeastPeriod_unique {α : Type*} {x : ℤ → α} {q₁ q₂ : ℕ}
    (h₁ : HasLeastPeriod x q₁) (h₂ : HasLeastPeriod x q₂) : q₁ = q₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₂.right q₁ h₁.left.left hlt h₁.left
  · exact h₁.right q₂ h₂.left.left hgt h₂.left

/-- Assemble the shift-commuting periodic injection `φ₀` on all periodic points of `X` of least
period `< n`, routing periods `< D.Q₀` into `markovShift T` and periods `D.Q₀ ≤ q < n` into
`SafePeriodic`. -/
private theorem exists_periodic_orbit_injection [Finite A] [Finite V]
    {X : Subshift A} {T : V → V → Prop} (D : MarkerCodeData X T) (n : ℕ)
    (hPer : ∀ p : ℕ, 1 ≤ p → X.leastPeriodCount p ≤ (markovShift T).leastPeriodCount p) :
    ∃ φ₀ : (ℤ → A) → (ℤ → V),
      (∀ x ∈ perSet X n, φ₀ x ∈ markovShift T) ∧
      (∀ x ∈ perSet X n, ∀ k : ℤ, φ₀ (shiftBy k x) = shiftBy k (φ₀ x)) ∧
      Set.InjOn φ₀ (perSet X n) ∧
      (∀ x ∈ perSet X n, ∀ q, HasLeastPeriod x q → HasLeastPeriod (φ₀ x) q) ∧
      (∀ x ∈ perSet X n, ∀ q, HasLeastPeriod x q → D.Q₀ ≤ q →
        φ₀ x ∈ SafePeriodic T D.u D.hu.choose (D.D + 1 + D.a.length) q) := by
  classical
  let SX (q : ℕ) : Set (ℤ → A) := {x | x ∈ X ∧ HasLeastPeriod x q}
  let SY (q : ℕ) : Set (ℤ → V) :=
    if D.Q₀ ≤ q then SafePeriodic T D.u D.hu.choose (D.D + 1 + D.a.length) q
    else {y | y ∈ markovShift T ∧ HasLeastPeriod y q}
  have hex_q : ∀ q : ℕ, 1 ≤ q → ∃ g : SX q → SY q, Function.Injective g ∧
      ∀ (x : SX q) (k : ℤ),
        (g ⟨shiftBy k x.val, (X.shiftBy_mem_iff k x.val).mpr x.property.left,
          (hasLeastPeriod_shiftBy_iff k x.val q).mpr x.property.right⟩).val =
          shiftBy k (g x).val := by
    intro q hq
    refine exists_shiftComm_inj_of_leastPeriod hq (X.finite_hasLeastPeriod q) ?_ ?_ ?_
      (fun _ hx => hx.right) ?_ ?_
    · by_cases hQ : D.Q₀ ≤ q
      · simp only [SY, hQ, ↓reduceIte]
        exact ((markovShift T).finite_hasLeastPeriod q).subset fun _ hy => ⟨hy.left, hy.right.left⟩
      · simp only [SY, hQ, ↓reduceIte]
        exact (markovShift T).finite_hasLeastPeriod q
    · intro x k
      exact and_congr (X.shiftBy_mem_iff k x) (hasLeastPeriod_shiftBy_iff k x q)
    · intro y k
      by_cases hQ : D.Q₀ ≤ q
      · simp only [SY, hQ, ↓reduceIte, safePeriodic_shiftBy_iff]
      · simp only [SY, hQ, ↓reduceIte]
        exact and_congr ((markovShift T).shiftBy_mem_iff k y) (hasLeastPeriod_shiftBy_iff k y q)
    · intro y hy
      by_cases hQ : D.Q₀ ≤ q
      · simp only [SY, hQ, ↓reduceIte] at hy
        exact hy.right.left
      · simp only [SY, hQ, ↓reduceIte] at hy
        exact hy.right
    · by_cases hQ : D.Q₀ ≤ q
      · simp only [SY, hQ, ↓reduceIte]
        exact (X.leastPeriodCount_eq_card q).symm ▸ D.hQ₀_safe q hQ
      · simp only [SY, hQ, ↓reduceIte]
        change Nat.card {x // x ∈ X ∧ HasLeastPeriod x q} ≤
          Nat.card {y // y ∈ markovShift T ∧ HasLeastPeriod y q}
        rw [← X.leastPeriodCount_eq_card q, ← (markovShift T).leastPeriodCount_eq_card q]
        exact hPer q hq
  choose g hg_inj hg_sh using hex_q
  let φ₀ : (ℤ → A) → (ℤ → V) := fun x =>
    if hx : x ∈ perSet X n then
      let q := hx.right.choose
      let hq := hx.right.choose_spec
      (g q hq.left ⟨x, hx.left, hq.right.right⟩).val
    else fun _ => D.v₀
  have hφ₀_at : ∀ {x : ℤ → A} (hx : x ∈ perSet X n) {q : ℕ} (hq1 : 1 ≤ q)
      (hlp : HasLeastPeriod x q), φ₀ x = (g q hq1 ⟨x, hx.left, hlp⟩).val := by
    intro x hx q hq1 hlp
    simp only [φ₀, hx, ↓reduceDIte]
    have hqeq : hx.right.choose = q := hasLeastPeriod_unique hx.right.choose_spec.right.right hlp
    subst hqeq
    rfl
  have hφ₀_lp : ∀ x ∈ perSet X n, ∀ q, HasLeastPeriod x q → HasLeastPeriod (φ₀ x) q := by
    intro x hx q hlp
    rcases hx.right with ⟨q', hq'1, _, hlp'⟩
    have hqeq : q' = q := hasLeastPeriod_unique hlp' hlp
    subst hqeq
    rw [hφ₀_at hx hq'1 hlp]
    have hmem := (g q' hq'1 ⟨x, hx.left, hlp⟩).property
    by_cases hQ : D.Q₀ ≤ q'
    · simp only [SY, hQ, ↓reduceIte] at hmem
      exact hmem.right.left
    · simp only [SY, hQ, ↓reduceIte] at hmem
      exact hmem.right
  refine ⟨φ₀, ?_, ?_, ?_, hφ₀_lp, ?_⟩
  · intro x hx
    rcases hx.right with ⟨q, hq1, _, hlp⟩
    rw [hφ₀_at hx hq1 hlp]
    have hmem := (g q hq1 ⟨x, hx.left, hlp⟩).property
    by_cases hQ : D.Q₀ ≤ q
    · simp only [SY, hQ, ↓reduceIte] at hmem
      exact hmem.left
    · simp only [SY, hQ, ↓reduceIte] at hmem
      exact hmem.left
  · intro x hx k
    rcases hx.right with ⟨q, hq1, _, hlp⟩
    have hxk := mem_perSet_shiftBy hx k
    rw [hφ₀_at hxk hq1 ((hasLeastPeriod_shiftBy_iff k x q).mpr hlp), hφ₀_at hx hq1 hlp]
    exact hg_sh q hq1 ⟨x, hx.left, hlp⟩ k
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases hx₁.right with ⟨q₁, hq₁1, _, hlp₁⟩
    rcases hx₂.right with ⟨q₂, hq₂1, _, hlp₂⟩
    have hqeq : q₁ = q₂ :=
      hasLeastPeriod_unique (hφ₀_lp x₁ hx₁ q₁ hlp₁) (heq ▸ hφ₀_lp x₂ hx₂ q₂ hlp₂)
    subst hqeq
    rw [hφ₀_at hx₁ hq₁1 hlp₁, hφ₀_at hx₂ hq₁1 hlp₂] at heq
    exact congrArg Subtype.val (hg_inj q₁ hq₁1 (Subtype.ext heq))
  · intro x hx q hlp hQ
    rcases hx.right with ⟨q', hq'1, _, hlp'⟩
    have hqeq : q' = q := hasLeastPeriod_unique hlp' hlp
    subst hqeq
    rw [hφ₀_at hx hq'1 hlp]
    have hmem := (g q' hq'1 ⟨x, hx.left, hlp⟩).property
    simpa only [SY, hQ, ↓reduceIte] using hmem

private theorem occursIn_periodicSeq_of_block_eq_uR [Finite A] {X : Subshift A} {T : V → V → Prop}
    (D : MarkerCodeData X T) {y : ℤ → V} {su : ℤ} {M : ℕ}
    (hM : M ≤ D.R * D.u.length)
    (huR : block y su (D.R * D.u.length) = (List.replicate D.R D.u).flatten) :
    OccursIn (block y su M) (periodicSeq D.u D.hu.choose) := by
  have h1 := congrArg (List.take M) huR
  rw [block_take, Nat.min_eq_left hM] at h1
  rw [h1]
  have hrep : OccursIn (List.replicate D.R D.u).flatten (periodicSeq D.u D.hu.choose) :=
    ⟨0, by
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      exact block_periodicSeq_flatten_replicate D.u D.hu.choose D.R⟩
  exact occursIn_of_infix (List.take_prefix _ _).isInfix hrep

/-- No periodic image `y = φ₀ p` (for `p ∈ perSet X n`) can contain both `u^R` and `a`. -/
private theorem not_uR_and_a_in_periodic [Finite A] {X : Subshift A} {T : V → V → Prop}
    (D : MarkerCodeData X T) {y : ℤ → V} {q : ℕ}
    (hlp : HasLeastPeriod y q)
    (hsafe : D.Q₀ ≤ q → y ∈ SafePeriodic T D.u D.hu.choose (D.D + 1 + D.a.length) q)
    {su sa : ℤ}
    (huR : block y su (D.R * D.u.length) = (List.replicate D.R D.u).flatten)
    (ha : block y sa D.a.length = D.a) : False := by
  by_cases hQ : q < D.Q₀
  · have hlen : q + D.u.length ≤ D.R * D.u.length :=
      le_trans (by omega : q + D.u.length ≤ D.Q₀ + D.u.length)
        (le_trans (le_max_left _ _) D.hR_large)
    have hblk : block y su (q + D.u.length) =
        block (shiftBy (-su) (periodicSeq D.u D.hu.choose)) su (q + D.u.length) := by
      have h1 := congrArg (List.take (q + D.u.length)) huR
      rw [block_take, Nat.min_eq_left hlen] at h1
      rw [h1, block_shiftBy, add_neg_cancel]
      have h2 := congrArg (List.take (q + D.u.length))
        (block_periodicSeq_flatten_replicate D.u D.hu.choose D.R)
      rw [block_take, Nat.min_eq_left hlen] at h2
      exact h2.symm
    have hper_sh : IsPeriodic (shiftBy (-su) (periodicSeq D.u D.hu.choose)) D.u.length :=
      (isPeriodic_shiftBy_iff _ _ _).mpr (isPeriodic_periodicSeq D.u D.hu.choose)
    have heq := isPeriodic_eq_of_block_eq_add hlp.left hper_sh su hblk
    have hocc : OccursIn D.a (shiftBy (-su) (periodicSeq D.u D.hu.choose)) :=
      ⟨sa, heq ▸ ha⟩
    exact D.ha_not_u ((occursIn_shiftBy_iff _ _ _).mp hocc)
  · exact (hsafe (by omega)).right.right su
      (occursIn_periodicSeq_of_block_eq_uR D (le_trans (le_max_right _ _) D.hR_large) huR)

end PeriodicOrbitInjection

section KriegerSufficiency

variable {A V : Type*}

/-- Radius `K = n^2 + 2n + 1` of the periodic neighborhood used in Krieger's marker coding. -/
private def perRadius (n : ℕ) : ℕ := n * n + 2 * n + 1

private theorem perRadius_ge (n : ℕ) : 2 * n + 1 ≤ perRadius n := by
  dsimp only [perRadius]
  omega

/-- Sequences `p` and `x` agree on the symmetric window `[-K, K]` of radius `perRadius n`. -/
private abbrev agreeK (n : ℕ) (p x : ℤ → A) : Prop :=
  block x (-(perRadius n : ℤ)) (2 * perRadius n + 1) =
    block p (-(perRadius n : ℤ)) (2 * perRadius n + 1)

private theorem agreeK_apply {n : ℕ} {p x : ℤ → A} (h : agreeK n p x) {d : ℤ}
    (hd1 : -(perRadius n : ℤ) ≤ d) (hd2 : d ≤ perRadius n) : x d = p d := by
  have h1 := (block_eq_iff x p (-(perRadius n : ℤ)) (-(perRadius n : ℤ))
    (2 * perRadius n + 1)).mp h (d + perRadius n).toNat (by omega)
  have hc : -(perRadius n : ℤ) + ((d + perRadius n).toNat : ℤ) = d := by omega
  rwa [hc] at h1

/-- `x` lies in the `perRadius n`-neighborhood of some periodic point in `perSet X n`. -/
private abbrev inPerNbhd (X : Subshift A) (n : ℕ) (x : ℤ → A) : Prop :=
  ∃ p ∈ perSet X n, agreeK n p x

/-- Bridge transition helper: consecutive entries inside `D.bridge u v` satisfy `T`. -/
private theorem bridge_step [Finite A] {X : Subshift A} {T : V → V → Prop} (D : MarkerCodeData X T)
    (u v : V) {k : ℕ} (hk : k + 1 < D.N) :
    T ((D.bridge u v)[k]'(by rw [D.hblen]; omega))
      ((D.bridge u v)[k + 1]'(by rw [D.hblen]; omega)) := by
  have hbw := isWalk_of_infix ⟨[u], [v], rfl⟩ (D.hbwalk u v)
  exact hbw k (by rw [D.hblen]; exact hk)

/-- Bridge transition helper: `u` transitions to the first entry of `D.bridge u v`. -/
private theorem bridge_first [Finite A] {X : Subshift A} {T : V → V → Prop} (D : MarkerCodeData X T)
    (u v : V) :
    T u ((D.bridge u v)[0]'(by rw [D.hblen]; have := D.hN1; omega)) := by
  have hstep := (isWalk_append_iff.mp (isWalk_append_iff.mp (D.hbwalk u v)).left).right.right
    (by simp) (by rw [D.hblen]; have := D.hN1; omega)
  simpa using hstep

/-- Bridge transition helper: the last entry of `D.bridge u v` transitions to `v`. -/
private theorem bridge_last [Finite A] {X : Subshift A} {T : V → V → Prop} (D : MarkerCodeData X T)
    (u v : V) :
    T ((D.bridge u v)[D.N - 1]'(by rw [D.hblen]; have := D.hN1; omega)) v := by
  have hN1 := D.hN1
  have hstep := (isWalk_append_iff.mp (D.hbwalk u v)).right.right
    (by simp) (by simp)
  have hlast : ([u] ++ D.bridge u v)[([u] ++ D.bridge u v).length - 1]'(by simp) =
      (D.bridge u v)[D.N - 1]'(by rw [D.hblen]; omega) := by
    rw [List.getElem_append_right (by simp [D.hblen]; omega)]
    congr 1
    simp [D.hblen]
  rw [hlast] at hstep
  exact hstep

/-- Packaged combinatorial coding data for Krieger's sliding-block embedding of a nonempty
subshift `X` into an essential mixing Markov shift `markovShift T`. -/
private structure KriegerCoder [Finite A] {X : Subshift A} {T : V → V → Prop}
    (D : MarkerCodeData X T) where
  n : ℕ
  hn_base : D.m.length + 2 * D.N + D.D * D.D + 2 ≤ n
  encode : ℕ → List A → List V
  henc_mem : ∀ L, n ≤ L → ∀ w ∈ X.blocks L,
    encode L w ∈ D.codewords (L - (D.m.length + 2 * D.N))
  henc_inj : ∀ L, n ≤ L → Set.InjOn (encode L) (X.blocks L)
  φ₀ : (ℤ → A) → (ℤ → V)
  hφ₀_mem : ∀ x ∈ perSet X n, φ₀ x ∈ markovShift T
  hφ₀_sh : ∀ x ∈ perSet X n, ∀ k : ℤ, φ₀ (shiftBy k x) = shiftBy k (φ₀ x)
  hφ₀_inj : Set.InjOn φ₀ (perSet X n)
  hφ₀_lp : ∀ x ∈ perSet X n, ∀ q, HasLeastPeriod x q → HasLeastPeriod (φ₀ x) q
  hφ₀_safe : ∀ x ∈ perSet X n, ∀ q, HasLeastPeriod x q → D.Q₀ ≤ q →
    φ₀ x ∈ SafePeriodic T D.u D.hu.choose (D.D + 1 + D.a.length) q
  R_F : ℕ
  F : (ℤ → A) → Prop
  hF_win : HasWindowRadius R_F F
  hF_sep : ∀ x ∈ X, ∀ i j : ℤ, i < j → F (shiftBy i x) → F (shiftBy j x) → (n : ℤ) ≤ j - i
  hF_cov : ∀ x ∈ X, ¬ inPerNbhd X n x → ∃ k : ℤ, -(n : ℤ) < k ∧ k < n ∧ F (shiftBy k x)

/-- Existence of a `KriegerCoder D` whenever `X` is nonempty and satisfies the periodic-point
inequalities `X.leastPeriodCount p ≤ (markovShift T).leastPeriodCount p`. -/
private theorem exists_kriegerCoder [Finite A] [Finite V]
    {X : Subshift A} {T : V → V → Prop} (D : MarkerCodeData X T)
    (hXne : (X : Set (ℤ → A)).Nonempty)
    (hPer : ∀ p : ℕ, 1 ≤ p → X.leastPeriodCount p ≤ (markovShift T).leastPeriodCount p) :
    Nonempty (KriegerCoder D) := by
  classical
  rcases Subshift.tendsto_log_blockCount_div hXne with ⟨hX, hhX, _⟩
  have hXη₂ : hX < D.η₂ := by
    have := D.hη₂_gt
    rwa [hhX, WithBot.coe_lt_coe] at this
  let lam₁ : ℝ := (hX + D.η₂) / 2
  have hXlam₁ : hX < lam₁ := by dsimp only [lam₁]; linarith
  have hlam₁η₂ : lam₁ < D.η₂ := by dsimp only [lam₁]; linarith
  have hevX := Subshift.eventually_blockCount_le_exp (X := X) (r := lam₁)
    (by rw [hhX, WithBot.coe_lt_coe]; exact hXlam₁)
  let pad : ℕ := D.m.length + 2 * D.N
  have hevExp : ∀ᶠ L : ℕ in Filter.atTop,
      Real.exp (lam₁ * L) ≤ Real.exp (D.η₂ * ((L - pad : ℕ) : ℝ)) := by
    have hlim : Filter.Tendsto (fun L : ℕ => (D.η₂ - lam₁) * L) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually_ge_atTop (D.η₂ * pad),
      Filter.eventually_ge_atTop pad] with L hL hLpad
    have hcast : ((L - pad : ℕ) : ℝ) = (L : ℝ) - pad := Nat.cast_sub hLpad
    exact Real.exp_le_exp.mpr (by rw [hcast]; linarith)
  have hallL : ∀ᶠ L : ℕ in Filter.atTop,
      pad + D.D * D.D + 2 ≤ L ∧
      (X.blockCount L : ℝ) ≤ Real.exp (lam₁ * L) ∧
      Real.exp (lam₁ * L) ≤ Real.exp (D.η₂ * ((L - pad : ℕ) : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (pad + D.D * D.D + 2), hevX, hevExp] with
      L h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rcases Filter.eventually_atTop.mp hallL with ⟨n, hn_all⟩
  have hn_base : pad + D.D * D.D + 2 ≤ n := (hn_all n le_rfl).left
  have hn1 : 1 ≤ n := by omega
  have hn_card : ∀ L, n ≤ L → X.blockCount L ≤ (D.codewords (L - pad)).card := by
    intro L hL
    rcases hn_all L hL with ⟨hLpad, h1, h2⟩
    have hDD : D.D * D.D ≤ L - pad := by omega
    have hR : (X.blockCount L : ℝ) ≤ ((D.codewords (L - pad)).card : ℝ) :=
      (h1.trans h2).trans (D.hcode_card hDD)
    exact_mod_cast hR
  have hex_enc : ∀ L : ℕ,
      ∃ enc : List A → List V, n ≤ L →
        (∀ w ∈ X.blocks L, enc w ∈ D.codewords (L - pad)) ∧
        Set.InjOn enc (X.blocks L) := by
    intro L
    by_cases hL : n ≤ L
    · have hfinL : (X.blocks L).Finite := X.blocks_finite L
      have _ : Fintype (X.blocks L) := hfinL.fintype
      have hcard_eq : Fintype.card (X.blocks L) = X.blockCount L := by
        rw [Subshift.blockCount_eq_card, Nat.card_eq_fintype_card]
      have hle : Fintype.card (X.blocks L) ≤ Fintype.card (D.codewords (L - pad)) := by
        rw [hcard_eq, Fintype.card_coe]
        exact hn_card L hL
      rcases Function.Embedding.nonempty_of_card_le hle with ⟨emb⟩
      refine ⟨fun w => if hw : w ∈ X.blocks L then (emb ⟨w, hw⟩).val else [], fun _ =>
        ⟨fun w hw => by simp only [hw, ↓reduceDIte]; exact (emb ⟨w, hw⟩).property,
         fun w₁ hw₁ w₂ hw₂ heq => ?_⟩⟩
      simp only [hw₁, hw₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (emb.injective (Subtype.ext heq))
    · exact ⟨fun _ => [], fun h => (hL h).elim⟩
  choose encode henc_spec using hex_enc
  rcases exists_periodic_orbit_injection D n hPer with
    ⟨φ₀, hφ₀_mem, hφ₀_sh, hφ₀_inj, hφ₀_lp, hφ₀_safe⟩
  have hInPer_win : HasWindowRadius (perRadius n) (inPerNbhd X n) := fun x y hblk => by
    simp only [inPerNbhd, agreeK, hblk]
  have hC_aper : ∀ x ∈ X, ¬ inPerNbhd X n x → ∀ q : ℕ, 0 < q → q < n → ¬ IsPeriodic x q := by
    intro x hx hxC q hq0 hqn hper
    rcases exists_hasLeastPeriod_of_isPeriodic hper with ⟨d, hdvd, hdlp⟩
    have hdlt : d < n := lt_of_le_of_lt (Nat.le_of_dvd hq0 hdvd) hqn
    exact hxC ⟨x, ⟨hx, d, hdlp.left.left, hdlt, hdlp⟩, rfl⟩
  rcases exists_markerSet hn1 hInPer_win.not hC_aper with
    ⟨R_F, F, hF_win, _, hF_sep, hF_cov⟩
  exact ⟨⟨n, hn_base, encode, fun L hL => (henc_spec L hL).left,
    fun L hL => (henc_spec L hL).right, φ₀, hφ₀_mem, hφ₀_sh, hφ₀_inj, hφ₀_lp, hφ₀_safe,
    R_F, F, hF_win, hF_sep, hF_cov⟩⟩

namespace KriegerCoder

variable [Finite A] {X : Subshift A} {T : V → V → Prop} {D : MarkerCodeData X T}

/-- Length of the marker plus two mixing bridges surrounding each codeword in a short gap. -/
private abbrev pad (_C : KriegerCoder D) : ℕ := D.m.length + 2 * D.N

/-- Sliding-block window radius of `C.localOut`. -/
private abbrev windowRadius (C : KriegerCoder D) : ℕ :=
  max (C.R_F + 3 * C.n) (perRadius C.n + C.n)

/-- Nearest marker at distance `≤ 3n` at or to the left of `0`. -/
private noncomputable def prevMarker (C : KriegerCoder D) (y : ℤ → A) : Option ℤ :=
  open Classical in
  if h : ∃ d : ℕ, d ≤ 3 * C.n ∧ C.F (shiftBy (-(d : ℤ)) y) then
    some (-(Nat.find h : ℤ))
  else none

/-- Nearest marker at distance `≤ 3n` strictly to the right of `0`. -/
private noncomputable def nextMarker (C : KriegerCoder D) (y : ℤ → A) : Option ℤ :=
  open Classical in
  if h : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 3 * C.n ∧ C.F (shiftBy (d : ℤ) y) then
    some (Nat.find h : ℤ)
  else none

/-- Local recovery of the unique periodic point in `perSet X C.n` agreeing with `shiftBy d y`
on `[-K, K]`, shifted back by `-d`. -/
private noncomputable def perAt (C : KriegerCoder D) (y : ℤ → A) (d : ℤ) : ℤ → A :=
  open Classical in
  if h : ∃ p ∈ perSet X C.n, agreeK C.n p (shiftBy d y) then
    shiftBy (-d) h.choose
  else fun _ => y 0

/-- Output block of length `L` coding a short gap word `w`
(`D.m ++ bridge ++ encode L w ++ bridge`). -/
private def shortWord (C : KriegerCoder D) (L : ℕ) (w : List A) : List V :=
  let c := C.encode L w
  if hc : 0 < c.length then
    D.m ++ D.bridge (D.m[D.m.length - 1]'(by have := D.hm_closed.choose; omega)) D.v₀ ++ c ++
      D.bridge (c[c.length - 1]'(by omega)) (D.m[0]'D.hm_closed.choose)
  else []

/-- Left-boundary output (`D.m` or left mixing bridge) for non-short gaps. -/
private noncomputable def leftBoundaryOut (C : KriegerCoder D) (y : ℤ → A) :
    Option ℤ → Option V
  | some a =>
    if h1 : -a < D.m.length then
      some (D.m[(-a).toNat]'(by have := D.hm_closed.choose; omega))
    else if h2 : -a < D.m.length + D.N then
      let p₀ := C.perAt y (a + C.n)
      some ((D.bridge (D.m[D.m.length - 1]'(by have := D.hm_closed.choose; omega))
        (C.φ₀ p₀ (a + D.m.length + D.N)))[(-a - D.m.length).toNat]'(by rw [D.hblen]; omega))
    else none
  | none => none

/-- Right-boundary output (right mixing bridge) for non-short gaps. -/
private noncomputable def rightBoundaryOut (C : KriegerCoder D) (y : ℤ → A) :
    Option ℤ → Option V
  | some b =>
    if h3 : 1 ≤ b ∧ b ≤ D.N then
      let p₀ := C.perAt y (b - C.n)
      some ((D.bridge (C.φ₀ p₀ (b - D.N - 1))
        (D.m[0]'D.hm_closed.choose))[(D.N - b).toNat]'(by rw [D.hblen]; omega))
    else none
  | none => none

/-- Periodic-anchor offset inside a non-short gap. -/
private def interiorOffset (C : KriegerCoder D) (pm nm : Option ℤ) : ℤ :=
  (pm.bind fun a => if -a < C.n then some (a + C.n) else none).getD
    ((nm.bind fun b => if b ≤ C.n then some (b - C.n) else none).getD 0)

/-- Unified non-short-gap boundary and interior dispatch for `C.localOut`. -/
private noncomputable def longOut (C : KriegerCoder D) (y : ℤ → A) (pm nm : Option ℤ) : V :=
  match C.leftBoundaryOut y pm with
  | some v => v
  | none =>
    match C.rightBoundaryOut y nm with
    | some v => v
    | none => C.φ₀ (C.perAt y (C.interiorOffset pm nm)) 0

/-- Local block rule evaluated at position `0` of `y`. -/
private noncomputable def localOut (C : KriegerCoder D) (y : ℤ → A) : V :=
  match C.prevMarker y, C.nextMarker y with
  | some a, some b =>
    if b - a < 3 * C.n then
      let L := (b - a).toNat
      let sw := C.shortWord L (block y a L)
      if h : (-a).toNat < sw.length then sw[(-a).toNat]'h else D.v₀
    else C.longOut y (some a) (some b)
  | pm, nm => C.longOut y pm nm

private theorem localOut_eq_longOut (C : KriegerCoder D) {y : ℤ → A}
    (hnotShort : ∀ a b, C.prevMarker y = some a → C.nextMarker y = some b → ¬ b - a < 3 * C.n) :
    C.localOut y = C.longOut y (C.prevMarker y) (C.nextMarker y) := by
  dsimp only [localOut]
  cases hp : C.prevMarker y <;> cases hn : C.nextMarker y
  · rfl
  · rfl
  · rfl
  · simp [hnotShort _ _ hp hn]

private theorem longOut_of_prev_lt_m (C : KriegerCoder D) (y : ℤ → A) {a : ℤ}
    (ha : -a < D.m.length) (nm : Option ℤ) :
    C.longOut y (some a) nm = D.m[(-a).toNat]'(by have := D.hm_closed.choose; omega) := by
  simp [longOut, leftBoundaryOut, ha]

private theorem longOut_of_prev_lt_bridge (C : KriegerCoder D) (y : ℤ → A) {a : ℤ}
    (h1 : ¬ -a < D.m.length) (h2 : -a < D.m.length + D.N) (nm : Option ℤ) :
    C.longOut y (some a) nm =
      (D.bridge (D.m[D.m.length - 1]'(by have := D.hm_closed.choose; omega))
        (C.φ₀ (C.perAt y (a + C.n)) (a + D.m.length + D.N)))[(-a - D.m.length).toNat]'(by
          rw [D.hblen]; omega) := by
  simp [longOut, leftBoundaryOut, h1, h2]

private theorem longOut_of_next_le_N (C : KriegerCoder D) (y : ℤ → A) {pm : Option ℤ}
    (hpm : ∀ a, pm = some a → ¬ -a < D.m.length + D.N) {b : ℤ} (hb : 1 ≤ b ∧ b ≤ D.N) :
    C.longOut y pm (some b) =
      (D.bridge (C.φ₀ (C.perAt y (b - C.n)) (b - D.N - 1))
        (D.m[0]'D.hm_closed.choose))[(D.N - b).toNat]'(by rw [D.hblen]; omega) := by
  cases pm with
  | none => simp [longOut, leftBoundaryOut, rightBoundaryOut, hb]
  | some a =>
    have ha := hpm a rfl
    have ha1 : ¬ -a < D.m.length := by omega
    simp [longOut, leftBoundaryOut, rightBoundaryOut, ha1, ha, hb]

private theorem longOut_interior (C : KriegerCoder D) (y : ℤ → A) {pm nm : Option ℤ}
    (hpm : ∀ a, pm = some a → ¬ -a < D.m.length + D.N)
    (hnm : ∀ b, nm = some b → ¬ (1 ≤ b ∧ b ≤ D.N)) :
    C.longOut y pm nm = C.φ₀ (C.perAt y (C.interiorOffset pm nm)) 0 := by
  have hL : C.leftBoundaryOut y pm = none := by
    cases pm with
    | none => rfl
    | some a =>
      have ha := hpm a rfl
      have ha1 : ¬ -a < D.m.length := by omega
      simp [leftBoundaryOut, ha1, ha]
  have hR : C.rightBoundaryOut y nm = none := by
    cases nm with
    | none => rfl
    | some b => simp [rightBoundaryOut, hnm b rfl]
  simp [longOut, hL, hR]

/-- The shift-commuting sequence map induced by `C.localOut`. -/
private noncomputable def codeFun (C : KriegerCoder D) (x : ℤ → A) : ℤ → V :=
  fun s => C.localOut (shiftBy s x)

/-- Two periodic points of period `< C.n` agreeing on any length-`(2 * C.n)` block are equal. -/
private theorem perSet_eq_of_block_eq (C : KriegerCoder D) {p₁ p₂ : ℤ → A}
    (hp₁ : p₁ ∈ perSet X C.n) (hp₂ : p₂ ∈ perSet X C.n) (i : ℤ)
    (hblk : block p₁ i (2 * C.n) = block p₂ i (2 * C.n)) : p₁ = p₂ := by
  rcases hp₁.right with ⟨q₁, _, hq₁n, hlp₁⟩
  rcases hp₂.right with ⟨q₂, _, hq₂n, hlp₂⟩
  have htake := congrArg (List.take (q₁ + q₂)) hblk
  rw [block_take, block_take, Nat.min_eq_left (by omega : q₁ + q₂ ≤ 2 * C.n)] at htake
  exact isPeriodic_eq_of_block_eq_add hlp₁.left hlp₂.left i htake

private theorem agreeK_unique (C : KriegerCoder D) {p₁ p₂ x : ℤ → A}
    (hp₁ : p₁ ∈ perSet X C.n) (hp₂ : p₂ ∈ perSet X C.n)
    (h₁ : agreeK C.n p₁ x) (h₂ : agreeK C.n p₂ x) : p₁ = p₂ := by
  have hK := perRadius_ge C.n
  refine C.perSet_eq_of_block_eq hp₁ hp₂ (-(perRadius C.n : ℤ)) ?_
  have ht := congrArg (List.take (2 * C.n)) (h₁.symm.trans h₂)
  rwa [block_take, block_take, Nat.min_eq_left (by omega : 2 * C.n ≤ 2 * perRadius C.n + 1)] at ht

private theorem agreeK_step (C : KriegerCoder D) {p₁ p₂ x : ℤ → A}
    (hp₁ : p₁ ∈ perSet X C.n) (hp₂ : p₂ ∈ perSet X C.n)
    (h₁ : agreeK C.n p₁ x) (h₂ : agreeK C.n p₂ (shift x)) : p₂ = shift p₁ := by
  have hK := perRadius_ge C.n
  have hsp₁ : shift p₁ ∈ perSet X C.n := by
    have := mem_perSet_shiftBy hp₁ 1
    simpa [shiftBy_one] using this
  refine C.perSet_eq_of_block_eq hp₂ hsp₁ (-(perRadius C.n : ℤ)) ?_
  rw [block_eq_iff]
  intro k hk
  have heq2 := (block_eq_iff (shift x) p₂ (-(perRadius C.n : ℤ)) (-(perRadius C.n : ℤ))
    (2 * perRadius C.n + 1)).mp h₂ k (by omega)
  have heq1 := (block_eq_iff x p₁ (-(perRadius C.n : ℤ)) (-(perRadius C.n : ℤ))
    (2 * perRadius C.n + 1)).mp h₁ (k + 1) (by omega)
  have hidx : -(perRadius C.n : ℤ) + ((k + 1 : ℕ) : ℤ) = -(perRadius C.n : ℤ) + k + 1 := by
    push_cast
    ring
  rw [hidx] at heq1
  simpa [shift] using heq2.symm.trans heq1

/-- If `shiftBy t x` lies in `inPerNbhd X C.n` for every `t ∈ [lo, hi]`, then a single
periodic point `p ∈ perSet X C.n` witnesses `agreeK` across the entire interval. -/
private theorem agreeK_interval (C : KriegerCoder D) {x : ℤ → A} {lo hi : ℤ} (hle : lo ≤ hi)
    (hIn : ∀ t : ℤ, lo ≤ t → t ≤ hi → inPerNbhd X C.n (shiftBy t x)) :
    ∃ p ∈ perSet X C.n, ∀ t : ℤ, lo ≤ t → t ≤ hi → agreeK C.n (shiftBy t p) (shiftBy t x) := by
  rcases hIn lo le_rfl hle with ⟨p₀, hp₀, hUK₀⟩
  let p : ℤ → A := shiftBy (-lo) p₀
  have hp : p ∈ perSet X C.n := mem_perSet_shiftBy hp₀ (-lo)
  refine ⟨p, hp, ?_⟩
  have hnat : ∀ d : ℕ, lo + d ≤ hi → agreeK C.n (shiftBy (lo + d) p) (shiftBy (lo + d) x) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa [p, shiftBy_shiftBy] using hUK₀
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      rcases hIn (lo + (d + 1 : ℕ)) (by omega) hd with ⟨p', hp', hUK'⟩
      have hsh_x : shift (shiftBy (lo + d) x) = shiftBy (lo + (d + 1 : ℕ)) x := by
        rw [← shiftBy_one, shiftBy_shiftBy]
        congr 1
        push_cast
        ring
      have hsh_p : shift (shiftBy (lo + d) p) = shiftBy (lo + (d + 1 : ℕ)) p := by
        rw [← shiftBy_one, shiftBy_shiftBy]
        congr 1
        push_cast
        ring
      have heq := C.agreeK_step (mem_perSet_shiftBy hp (lo + d)) hp' hprev (hsh_x ▸ hUK')
      rwa [heq, hsh_p] at hUK'
  intro t ht1 ht2
  have hEq : lo + ((t - lo).toNat : ℤ) = t := by omega
  have h := hnat (t - lo).toNat (by omega)
  rwa [hEq] at h

/-- Absence of markers on `(t - n, t + n)` forces `shiftBy t x` into `inPerNbhd X C.n`. -/
private theorem inPerNbhd_of_no_marker (C : KriegerCoder D) {x : ℤ → A} (hx : x ∈ X) (t : ℤ)
    (hno : ∀ s : ℤ, t - C.n < s → s < t + C.n → ¬ C.F (shiftBy s x)) :
    inPerNbhd X C.n (shiftBy t x) := by
  by_contra hnot
  rcases C.hF_cov (shiftBy t x) ((X.shiftBy_mem_iff t x).mpr hx) hnot with ⟨k, hk1, hk2, hFk⟩
  rw [shiftBy_shiftBy] at hFk
  exact hno (k + t) (by omega) (by omega) hFk

private theorem perAt_eq (C : KriegerCoder D) {y : ℤ → A} {d : ℤ} {p : ℤ → A}
    (hp : p ∈ perSet X C.n) (hUK : agreeK C.n (shiftBy d p) (shiftBy d y)) :
    C.perAt y d = p := by
  classical
  have hdp : shiftBy d p ∈ perSet X C.n := mem_perSet_shiftBy hp d
  have hex : ∃ p' ∈ perSet X C.n, agreeK C.n p' (shiftBy d y) := ⟨shiftBy d p, hdp, hUK⟩
  simp only [perAt, hex, ↓reduceDIte]
  have huniq := C.agreeK_unique hex.choose_spec.left hdp hex.choose_spec.right hUK
  rw [huniq, shiftBy_shiftBy, neg_add_cancel, shiftBy_zero]

private theorem prevMarker_eq_some (C : KriegerCoder D) {x : ℤ → A} {s i : ℤ}
    (hdist : s - 3 * C.n ≤ i) (hi : i ≤ s) (hFi : C.F (shiftBy i x))
    (hno : ∀ t : ℤ, i < t → t ≤ s → ¬ C.F (shiftBy t x)) :
    C.prevMarker (shiftBy s x) = some (i - s) := by
  classical
  have hex : ∃ d : ℕ, d ≤ 3 * C.n ∧ C.F (shiftBy (-(d : ℤ)) (shiftBy s x)) := by
    refine ⟨(s - i).toNat, by omega, ?_⟩
    rw [shiftBy_shiftBy]
    have hEq : -((s - i).toNat : ℤ) + s = i := by omega
    rwa [hEq]
  simp only [prevMarker, hex, ↓reduceDIte]
  have hfind : Nat.find hex = (s - i).toNat := by
    apply le_antisymm
    · refine Nat.find_min' hex ⟨by omega, ?_⟩
      rw [shiftBy_shiftBy]
      have hEq : -((s - i).toNat : ℤ) + s = i := by omega
      rwa [hEq]
    · by_contra hlt
      have hspec := Nat.find_spec hex
      rw [shiftBy_shiftBy] at hspec
      exact hno (-(Nat.find hex : ℤ) + s) (by omega) (by omega) hspec.right
  rw [hfind]
  congr 1
  omega

private theorem prevMarker_eq_none (C : KriegerCoder D) {x : ℤ → A} {s : ℤ}
    (hno : ∀ t : ℤ, s - 3 * C.n ≤ t → t ≤ s → ¬ C.F (shiftBy t x)) :
    C.prevMarker (shiftBy s x) = none := by
  classical
  have hnot : ¬ ∃ d : ℕ, d ≤ 3 * C.n ∧ C.F (shiftBy (-(d : ℤ)) (shiftBy s x)) := by
    rintro ⟨d, hd, hFd⟩
    rw [shiftBy_shiftBy] at hFd
    exact hno (-(d : ℤ) + s) (by omega) (by omega) hFd
  simp only [prevMarker, hnot, ↓reduceDIte]

private theorem nextMarker_eq_some (C : KriegerCoder D) {x : ℤ → A} {s j : ℤ}
    (hj : s < j) (hdist : j ≤ s + 3 * C.n) (hFj : C.F (shiftBy j x))
    (hno : ∀ t : ℤ, s < t → t < j → ¬ C.F (shiftBy t x)) :
    C.nextMarker (shiftBy s x) = some (j - s) := by
  classical
  have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 3 * C.n ∧ C.F (shiftBy (d : ℤ) (shiftBy s x)) := by
    refine ⟨(j - s).toNat, by omega, by omega, ?_⟩
    rw [shiftBy_shiftBy]
    have hEq : ((j - s).toNat : ℤ) + s = j := by omega
    rwa [hEq]
  simp only [nextMarker, hex, ↓reduceDIte]
  have hfind : Nat.find hex = (j - s).toNat := by
    apply le_antisymm
    · refine Nat.find_min' hex ⟨by omega, by omega, ?_⟩
      rw [shiftBy_shiftBy]
      have hEq : ((j - s).toNat : ℤ) + s = j := by omega
      rwa [hEq]
    · by_contra hlt
      have hspec := Nat.find_spec hex
      rw [shiftBy_shiftBy] at hspec
      exact hno ((Nat.find hex : ℤ) + s) (by omega) (by omega) hspec.right.right
  rw [hfind]
  congr 1
  omega

private theorem nextMarker_eq_none (C : KriegerCoder D) {x : ℤ → A} {s : ℤ}
    (hno : ∀ t : ℤ, s < t → t ≤ s + 3 * C.n → ¬ C.F (shiftBy t x)) :
    C.nextMarker (shiftBy s x) = none := by
  classical
  have hnot : ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ 3 * C.n ∧ C.F (shiftBy (d : ℤ) (shiftBy s x)) := by
    rintro ⟨d, hd1, hd2, hFd⟩
    rw [shiftBy_shiftBy] at hFd
    exact hno ((d : ℤ) + s) (by omega) (by omega) hFd
  simp only [nextMarker, hnot, ↓reduceDIte]

/-- Length, Markov walk legality, marker prefix, codeword infix, and closing transition of
`C.shortWord L w` for `L ≥ C.n` and `w ∈ X.blocks L`. -/
private theorem shortWord_spec (C : KriegerCoder D) {L : ℕ} (hL : C.n ≤ L)
    {w : List A} (hw : w ∈ X.blocks L) :
    (C.shortWord L w).length = L ∧ IsWalk T (C.shortWord L w) ∧
    (C.shortWord L w).take D.m.length = D.m ∧
    ((C.shortWord L w).drop (D.m.length + D.N)).take (L - C.pad) = C.encode L w ∧
    ∃ hpos : 0 < (C.shortWord L w).length,
      T ((C.shortWord L w)[(C.shortWord L w).length - 1]'(by omega))
        (D.m[0]'D.hm_closed.choose) := by
  have hLm_pos : 0 < D.m.length := D.hm_closed.choose
  have hN1 : 1 ≤ D.N := D.hN1
  have hn_base := C.hn_base
  have hpad : C.pad = D.m.length + 2 * D.N := rfl
  have hDD : D.D * D.D ≤ L - C.pad := by omega
  have hcMem := C.henc_mem L hL w hw
  rcases D.hcode_mem hDD (C.encode L w) hcMem with ⟨hclen, hcl, hc0, _⟩
  have hcpos : 0 < (C.encode L w).length := hcl.choose
  have hsw_eq : C.shortWord L w =
      D.m ++ D.bridge (D.m[D.m.length - 1]'(by omega)) D.v₀ ++ C.encode L w ++
      D.bridge ((C.encode L w)[(C.encode L w).length - 1]'(by omega)) (D.m[0]'hLm_pos) := by
    simp only [shortWord, hcpos, ↓reduceDIte]
  have hlen : (C.shortWord L w).length = L := by
    rw [hsw_eq]
    simp only [List.length_append, D.hblen, hclen]
    omega
  let pre := D.m ++ D.bridge (D.m[D.m.length - 1]'(by omega)) D.v₀ ++ C.encode L w
  have hm_b1_c : IsWalk T pre :=
    isWalk_append_bridge_append D.hm_closed.choose_spec.left hcl.choose_spec.left hLm_pos hcpos
      (by rw [hc0]; exact D.hbwalk _ _)
  have hpre_pos : 0 < pre.length := by simp [pre]; omega
  have hpre_0 : pre[0]'hpre_pos = D.m[0]'hLm_pos := by
    dsimp only [pre]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hLm_pos]
  have hpre_last : pre[pre.length - 1]'(by omega) =
      (C.encode L w)[(C.encode L w).length - 1]'(by omega) := by
    dsimp only [pre]
    rw [List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega
  have hclosed : IsClosedWalk T (C.shortWord L w) := by
    rw [hsw_eq]
    refine isClosedWalk_append_bridge_closed hm_b1_c hpre_pos ?_
    rw [hpre_last, hpre_0]
    exact D.hbwalk _ _
  have hsw_0 : (C.shortWord L w)[0]'hclosed.choose = D.m[0]'hLm_pos := by
    simp only [hsw_eq]
    rw [List.getElem_append_left hpre_pos]
    exact hpre_0
  refine ⟨hlen, hclosed.choose_spec.left, ?_, ?_, hclosed.choose, hsw_0 ▸ hclosed.choose_spec.right⟩
  · rw [hsw_eq]
    simp only [List.append_assoc]
    exact List.take_left
  · rw [hsw_eq]
    have hpre : (D.m ++ D.bridge (D.m[D.m.length - 1]'(by omega)) D.v₀).length =
        D.m.length + D.N := by
      simp [D.hblen]
    rw [List.append_assoc (D.m ++ _), List.drop_left' hpre, ← hclen, List.take_left]

/-- `C.localOut` depends only on the finite block of radius `C.windowRadius` around `0`. -/
private theorem localOut_window (C : KriegerCoder D) {y₁ y₂ : ℤ → A}
    (hblk : block y₁ (-(C.windowRadius : ℤ)) (2 * C.windowRadius + 1) =
      block y₂ (-(C.windowRadius : ℤ)) (2 * C.windowRadius + 1)) :
    C.localOut y₁ = C.localOut y₂ := by
  classical
  have hn_base := C.hn_base
  have hcoord : ∀ t : ℤ, t.natAbs ≤ C.windowRadius → y₁ t = y₂ t := fun t ht => by
    have h1 := (block_eq_iff y₁ y₂ (-(C.windowRadius : ℤ)) (-(C.windowRadius : ℤ))
      (2 * C.windowRadius + 1)).mp hblk (t + C.windowRadius).toNat (by omega)
    rwa [show -(C.windowRadius : ℤ) + ((t + C.windowRadius).toNat : ℤ) = t by omega] at h1
  have hfind_congr : ∀ {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
      [Decidable (∃ d, P d)] [Decidable (∃ d, Q d)] (f : ℕ → ℤ),
      (∀ d, P d ↔ Q d) →
      (if h : ∃ d, P d then some (f (Nat.find h)) else none) =
      (if h : ∃ d, Q d then some (f (Nat.find h)) else none) := by
    intro P Q _ _ _ _ f hiff
    have hex : (∃ d, P d) ↔ (∃ d, Q d) := exists_congr hiff
    by_cases h1 : ∃ d, P d
    · have h2 := hex.mp h1
      simp only [h1, h2, ↓reduceDIte]
      congr 2
      exact le_antisymm
        (Nat.find_min' h1 ((hiff _).mpr (Nat.find_spec h2)))
        (Nat.find_min' h2 ((hiff _).mp (Nat.find_spec h1)))
    · have h2 : ¬ ∃ d, Q d := mt hex.mpr h1
      simp only [h1, h2, ↓reduceDIte]
  have hWRF : C.R_F + 3 * C.n ≤ C.windowRadius := le_max_left _ _
  have hWRK : perRadius C.n + C.n ≤ C.windowRadius := le_max_right _ _
  have hblkF : block y₁ (-((C.R_F + 3 * C.n : ℕ) : ℤ)) (2 * (C.R_F + 3 * C.n) + 1) =
      block y₂ (-((C.R_F + 3 * C.n : ℕ) : ℤ)) (2 * (C.R_F + 3 * C.n) + 1) :=
    (block_eq_iff _ _ _ _ _).mpr fun k hk => hcoord _ (by omega)
  have hF_iff : ∀ k : ℤ, k.natAbs ≤ 3 * C.n →
      (C.F (shiftBy k y₁) ↔ C.F (shiftBy k y₂)) := fun k hk =>
    (C.hF_win.shiftBy k).mono (by omega) y₁ y₂ hblkF
  have hpm : C.prevMarker y₁ = C.prevMarker y₂ := by
    simp only [prevMarker]
    exact hfind_congr (fun d => -(d : ℤ)) fun d =>
      and_congr_right fun (hd : d ≤ 3 * C.n) => hF_iff (-(d : ℤ)) (by omega)
  have hnm : C.nextMarker y₁ = C.nextMarker y₂ := by
    simp only [nextMarker]
    exact hfind_congr (fun d => (d : ℤ)) fun d =>
      and_congr_right fun (_ : 1 ≤ d) => and_congr_right fun (hd : d ≤ 3 * C.n) =>
        hF_iff (d : ℤ) (by omega)
  have hpa : ∀ d : ℤ, d.natAbs ≤ C.n → C.perAt y₁ d = C.perAt y₂ d := by
    intro d hd
    have hblk_d : block (shiftBy d y₁) (-(perRadius C.n : ℤ)) (2 * perRadius C.n + 1) =
        block (shiftBy d y₂) (-(perRadius C.n : ℤ)) (2 * perRadius C.n + 1) :=
      (block_eq_iff _ _ _ _ _).mpr fun k hk => hcoord (-(perRadius C.n : ℤ) + k + d) (by omega)
    have hiff : ∀ p : ℤ → A, agreeK C.n p (shiftBy d y₁) ↔ agreeK C.n p (shiftBy d y₂) :=
      fun p => by simp only [agreeK, hblk_d]
    by_cases h1 : ∃ p ∈ perSet X C.n, agreeK C.n p (shiftBy d y₁)
    · have hdp := mem_perSet_shiftBy h1.choose_spec.left (-d)
      have hUK1 : agreeK C.n (shiftBy d (shiftBy (-d) h1.choose)) (shiftBy d y₁) := by
        rw [shiftBy_shiftBy, add_neg_cancel, shiftBy_zero]
        exact h1.choose_spec.right
      exact (C.perAt_eq hdp hUK1).trans (C.perAt_eq hdp ((hiff _).mp hUK1)).symm
    · have h2 : ¬ ∃ p ∈ perSet X C.n, agreeK C.n p (shiftBy d y₂) := fun ⟨p, hp, hUK⟩ =>
        h1 ⟨p, hp, (hiff p).mpr hUK⟩
      simp only [perAt, h1, h2, ↓reduceDIte, hcoord 0 (by simp)]
  have hprev_bd : ∀ a : ℤ, C.prevMarker y₁ = some a → -(3 * C.n : ℤ) ≤ a ∧ a ≤ 0 := by
    intro a ha
    simp only [prevMarker] at ha
    split_ifs at ha with h
    have := Nat.find_spec h
    have := Option.some.inj ha
    omega
  have hnext_bd : ∀ b : ℤ, C.nextMarker y₁ = some b → 1 ≤ b ∧ b ≤ 3 * C.n := by
    intro b hb
    simp only [nextMarker] at hb
    split_ifs at hb with h
    have := Nat.find_spec h
    have := Option.some.inj hb
    omega
  have hlong : C.longOut y₁ (C.prevMarker y₁) (C.nextMarker y₁) =
      C.longOut y₂ (C.prevMarker y₁) (C.nextMarker y₁) := by
    have hL : C.leftBoundaryOut y₁ (C.prevMarker y₁) = C.leftBoundaryOut y₂ (C.prevMarker y₁) := by
      cases hp : C.prevMarker y₁ with
      | none => rfl
      | some a =>
        have haa := hprev_bd a hp
        dsimp only [leftBoundaryOut]
        split_ifs <;> first | rfl | simp only [hpa (a + C.n) (by omega)]
    have hR : C.rightBoundaryOut y₁ (C.nextMarker y₁) =
        C.rightBoundaryOut y₂ (C.nextMarker y₁) := by
      cases hn : C.nextMarker y₁ with
      | none => rfl
      | some b =>
        have hbb := hnext_bd b hn
        dsimp only [rightBoundaryOut]
        split_ifs <;> first | rfl | simp only [hpa (b - C.n) (by omega)]
    have hI : (C.interiorOffset (C.prevMarker y₁) (C.nextMarker y₁)).natAbs ≤ C.n := by
      have hnmI : (((C.nextMarker y₁).bind fun b =>
          if b ≤ C.n then some (b - C.n) else none).getD 0).natAbs ≤ C.n := by
        cases hn : C.nextMarker y₁ with
        | none => simp
        | some b =>
          have hbb := hnext_bd b hn
          simp only [Option.bind_some]
          split_ifs <;> simp
          omega
      dsimp only [interiorOffset]
      cases hp : C.prevMarker y₁ with
      | none => exact hnmI
      | some a =>
        have haa := hprev_bd a hp
        simp only [Option.bind_some]
        split_ifs
        · simp
          omega
        · exact hnmI
    dsimp only [longOut]
    rw [hL, hR, hpa _ hI]
  dsimp only [localOut]
  rw [← hpm, ← hnm]
  cases hpa1 : C.prevMarker y₁ with
  | none =>
    cases hna1 : C.nextMarker y₁ <;> simpa [hpa1, hna1] using hlong
  | some a =>
    cases hna1 : C.nextMarker y₁ with
    | none => simpa [hpa1, hna1] using hlong
    | some b =>
      have haa := hprev_bd a hpa1
      have hbb := hnext_bd b hna1
      by_cases h0 : b - a < 3 * C.n
      · simp only [h0, ↓reduceIte]
        have hblk_ab : block y₁ a (b - a).toNat = block y₂ a (b - a).toNat :=
          (block_eq_iff _ _ _ _ _).mpr fun k hk => hcoord (a + k) (by omega)
        simp only [hblk_ab]
      · simp only [h0, ↓reduceIte]
        simpa [hpa1, hna1] using hlong

/-- Evaluation of `C.codeFun x` on a short gap `[i, j)` (`i < j`, `j - i < 3 * C.n`). -/
private theorem codeFun_shortGap (C : KriegerCoder D) {x : ℤ → A} (hx : x ∈ X) {i j : ℤ}
    (hij : i < j) (hgap : j - i < 3 * C.n)
    (hFi : C.F (shiftBy i x)) (hFj : C.F (shiftBy j x))
    (hno : ∀ t : ℤ, i < t → t < j → ¬ C.F (shiftBy t x)) :
    C.n ≤ (j - i).toNat ∧
    ∃ hlen : (C.shortWord (j - i).toNat (block x i (j - i).toNat)).length = (j - i).toNat,
      ∀ s : ℤ, (hs1 : i ≤ s) → (hs2 : s < j) →
        C.codeFun x s = (C.shortWord (j - i).toNat (block x i (j - i).toNat))[(s - i).toNat]'(by
          rw [hlen]; omega) := by
  let L := (j - i).toNat
  have hLge : C.n ≤ L := by
    have := C.hF_sep x hx i j hij hFi hFj
    dsimp only [L]
    omega
  have hsw := C.shortWord_spec hLge ⟨X.block_mem_language hx i L, length_block _ _ _⟩
  refine ⟨hLge, hsw.left, fun s his hsj => ?_⟩
  have hpm := C.prevMarker_eq_some (x := x) (s := s) (i := i) (by omega) his hFi
    (fun t ht1 ht2 => hno t ht1 (by omega))
  have hnm := C.nextMarker_eq_some (x := x) (s := s) (j := j) hsj (by omega) hFj
    (fun t ht1 ht2 => hno t (by omega) ht2)
  dsimp only [codeFun, localOut]
  rw [hpm, hnm]
  have hdiff : (j - s) - (i - s) < 3 * C.n := by omega
  simp only [hdiff, ↓reduceIte]
  have hLeq : ((j - s) - (i - s)).toNat = L := by
    dsimp only [L]
    congr 1
    omega
  have hblk : block (shiftBy s x) (i - s) L = block x i L := by
    rw [block_shiftBy, sub_add_cancel]
  have hoff : (-(i - s)).toNat = (s - i).toNat := by
    congr 1
    omega
  have hlt_sw : (s - i).toNat < (C.shortWord L (block x i L)).length := by
    rw [hsw.left]
    dsimp only [L]
    omega
  simp only [hLeq, hblk, hoff, hlt_sw, ↓reduceDIte]
  rfl

/-- Evaluation of `C.codeFun x` on a markerless orbit (`∀ t, ¬ C.F (shiftBy t x)`). -/
private theorem codeFun_markerless (C : KriegerCoder D) {x : ℤ → A} (hx : x ∈ X)
    (hno : ∀ t : ℤ, ¬ C.F (shiftBy t x)) :
    x ∈ perSet X C.n ∧ ∀ s : ℤ, C.codeFun x s = C.φ₀ x s := by
  have hIn : ∀ t : ℤ, inPerNbhd X C.n (shiftBy t x) := fun t =>
    C.inPerNbhd_of_no_marker hx t fun s _ _ => hno s
  rcases hIn 0 with ⟨p, hp, hUK0⟩
  have hall : ∀ t : ℤ, agreeK C.n (shiftBy t p) (shiftBy t x) := by
    intro t
    by_cases ht : 0 ≤ t
    · rcases C.agreeK_interval ht (fun r _ _ => hIn r) with ⟨p', hp', hUK'⟩
      have heq : p' = p := C.agreeK_unique hp' hp (by simpa using hUK' 0 le_rfl ht) hUK0
      rw [← heq]
      exact hUK' t ht le_rfl
    · rcases C.agreeK_interval (by omega : t ≤ 0) (fun r _ _ => hIn r) with ⟨p', hp', hUK'⟩
      have heq : p' = p := C.agreeK_unique hp' hp (by simpa using hUK' 0 (by omega) le_rfl) hUK0
      rw [← heq]
      exact hUK' t le_rfl (by omega)
  have hxp : x = p := by
    funext t
    have h := agreeK_apply (hall t) (d := 0) (by omega) (by omega)
    simpa [shiftBy_apply] using h
  subst hxp
  refine ⟨hp, fun s => ?_⟩
  have hpm := C.prevMarker_eq_none (x := x) (s := s) fun t _ _ => hno t
  have hnm := C.nextMarker_eq_none (x := x) (s := s) fun t _ _ => hno t
  dsimp only [codeFun]
  rw [C.localOut_eq_longOut (by simp [hpm]), hpm, hnm]
  simp only [longOut, leftBoundaryOut, rightBoundaryOut, interiorOffset, Option.bind_none,
    Option.getD_none]
  have hps := C.perAt_eq (y := shiftBy s x) (d := 0) (p := shiftBy s x)
    (mem_perSet_shiftBy hp s) rfl
  rw [hps, C.hφ₀_sh x hp s]
  simp

/-- Evaluation of `C.codeFun x` on a long gap `[i, j)` (`3 * C.n ≤ j - i`). -/
private theorem codeFun_longGap (C : KriegerCoder D) {x : ℤ → A} (hx : x ∈ X) {i j : ℤ}
    (hgap : 3 * C.n ≤ j - i) (hFi : C.F (shiftBy i x)) (hFj : C.F (shiftBy j x))
    (hno : ∀ t : ℤ, i < t → t < j → ¬ C.F (shiftBy t x)) :
    ∃ p ∈ perSet X C.n,
      (∀ s : ℤ, i ≤ s → s ≤ j → x s = p s) ∧
      (∀ s : ℤ, (hs1 : i ≤ s) → (hs2 : s < i + D.m.length) →
        C.codeFun x s = D.m[(s - i).toNat]'(by omega)) ∧
      (∀ s : ℤ, (hs1 : i + D.m.length ≤ s) → (hs2 : s < i + D.m.length + D.N) →
        C.codeFun x s =
          (D.bridge (D.m[D.m.length - 1]'(by have := D.hm_closed.choose; omega))
            (C.φ₀ p (i + D.m.length + D.N)))[(s - (i + D.m.length)).toNat]'(by
              rw [D.hblen]; omega)) ∧
      (∀ s : ℤ, i + D.m.length + D.N ≤ s → s < j - D.N → C.codeFun x s = C.φ₀ p s) ∧
      (∀ s : ℤ, (hs1 : j - D.N ≤ s) → (hs2 : s < j) →
        C.codeFun x s =
          (D.bridge (C.φ₀ p (j - D.N - 1)) (D.m[0]'D.hm_closed.choose))[
            (s - (j - D.N)).toNat]'(by rw [D.hblen]; omega)) := by
  have hn_base := C.hn_base
  have hLm_pos := D.hm_closed.choose
  have hN1 := D.hN1
  have hIn : ∀ t : ℤ, i + C.n ≤ t → t ≤ j - C.n → inPerNbhd X C.n (shiftBy t x) :=
    fun t ht1 ht2 => C.inPerNbhd_of_no_marker hx t fun s hs1 hs2 => hno s (by omega) (by omega)
  rcases C.agreeK_interval (by omega : i + C.n ≤ j - C.n) hIn with ⟨p, hp, hUKp⟩
  have hxp : ∀ s : ℤ, i ≤ s → s ≤ j → x s = p s := by
    have hK := perRadius_ge C.n
    intro s hs1 hs2
    by_cases h1 : s < i + C.n
    · have h := agreeK_apply (hUKp (i + C.n) le_rfl (by omega)) (d := s - (i + C.n))
        (by omega) (by omega)
      simpa [shiftBy_apply] using h
    · by_cases h2 : s ≤ j - C.n
      · have h := agreeK_apply (hUKp s (by omega) h2) (d := 0) (by omega) (by omega)
        simpa [shiftBy_apply] using h
      · have h := agreeK_apply (hUKp (j - C.n) (by omega) le_rfl) (d := s - (j - C.n))
          (by omega) (by omega)
        simpa [shiftBy_apply] using h
  have hperAt_at : ∀ s t : ℤ, i + C.n ≤ t → t ≤ j - C.n →
      C.perAt (shiftBy s x) (t - s) = shiftBy s p := by
    intro s t ht1 ht2
    refine C.perAt_eq (mem_perSet_shiftBy hp s) ?_
    rw [shiftBy_shiftBy (t - s) s p, shiftBy_shiftBy (t - s) s x, sub_add_cancel]
    exact hUKp t ht1 ht2
  have hpm_at : ∀ s : ℤ, i ≤ s → s < j →
      C.prevMarker (shiftBy s x) = if s - 3 * C.n ≤ i then some (i - s) else none := by
    intro s hs1 hs2
    split_ifs with h
    · exact C.prevMarker_eq_some h hs1 hFi fun t ht1 ht2 => hno t ht1 (by omega)
    · exact C.prevMarker_eq_none fun t ht1 ht2 => hno t (by omega) (by omega)
  have hnm_at : ∀ s : ℤ, i ≤ s → s < j →
      C.nextMarker (shiftBy s x) = if j ≤ s + 3 * C.n then some (j - s) else none := by
    intro s hs1 hs2
    split_ifs with h
    · exact C.nextMarker_eq_some hs2 h hFj fun t ht1 ht2 => hno t (by omega) ht2
    · exact C.nextMarker_eq_none fun t ht1 ht2 => hno t (by omega) (by omega)
  have hlong : ∀ s : ℤ, i ≤ s → s < j →
      C.codeFun x s = C.longOut (shiftBy s x)
        (C.prevMarker (shiftBy s x)) (C.nextMarker (shiftBy s x)) := fun s hs1 hs2 => by
    refine C.localOut_eq_longOut fun a b ha hb => ?_
    rw [hpm_at s hs1 hs2] at ha
    rw [hnm_at s hs1 hs2] at hb
    split_ifs at ha
    split_ifs at hb
    have := Option.some.inj ha
    have := Option.some.inj hb
    omega
  have hpm_no : ∀ (s a : ℤ), i + D.m.length + D.N ≤ s →
      (if s - 3 * C.n ≤ i then some (i - s) else none) = some a →
      ¬ -a < D.m.length + D.N := by
    intro s a hs ha
    split_ifs at ha
    have := Option.some.inj ha
    omega
  refine ⟨p, hp, hxp, ?_, ?_, ?_, ?_⟩
  · intro s hs1 hs2
    rw [hlong s hs1 (by omega), hpm_at s hs1 (by omega)]
    simp only [show s - 3 * C.n ≤ i by omega, ↓reduceIte]
    rw [C.longOut_of_prev_lt_m _ (by omega)]
    congr 1
    omega
  · intro s hs1 hs2
    rw [hlong s (by omega) (by omega), hpm_at s (by omega) (by omega)]
    simp only [show s - 3 * C.n ≤ i by omega, ↓reduceIte]
    rw [C.longOut_of_prev_lt_bridge _ (by omega) (by omega)]
    have hpa : C.perAt (shiftBy s x) (i - s + C.n) = shiftBy s p := by
      simpa [show (i + C.n) - s = i - s + C.n by ring] using hperAt_at s (i + C.n) le_rfl (by omega)
    have harg : i - s + D.m.length + D.N + s = i + D.m.length + D.N := by ring
    simp only [hpa, C.hφ₀_sh p hp s, shiftBy_apply, harg]
    congr 1
    omega
  · intro s hs1 hs2
    have hnm_no : ∀ b, (if j ≤ s + 3 * C.n then some (j - s) else none) = some b →
        ¬ (1 ≤ b ∧ b ≤ D.N) := by
      intro b hb
      split_ifs at hb
      have := Option.some.inj hb
      omega
    rw [hlong s (by omega) (by omega), hpm_at s (by omega) (by omega),
      hnm_at s (by omega) (by omega),
      C.longOut_interior (hpm := fun a => hpm_no s a hs1) (hnm := hnm_no)]
    set d := C.interiorOffset
      (if s - 3 * C.n ≤ i then some (i - s) else none)
      (if j ≤ s + 3 * C.n then some (j - s) else none)
    have hd : i + C.n ≤ s + d ∧ s + d ≤ j - C.n := by
      dsimp only [d, interiorOffset]
      by_cases h1 : s - 3 * C.n ≤ i <;> by_cases h2 : j ≤ s + 3 * C.n <;>
        simp only [h1, h2, ↓reduceIte, Option.bind_some, Option.bind_none, Option.getD_none]
      · split_ifs <;> simp <;> omega
      · split_ifs <;> simp <;> omega
      · split_ifs <;> simp <;> omega
      · omega
    have hpa : C.perAt (shiftBy s x) d = shiftBy s p := by
      simpa [show (s + d) - s = d by ring] using hperAt_at s (s + d) hd.left hd.right
    rw [hpa, C.hφ₀_sh p hp s]
    simp
  · intro s hs1 hs2
    rw [hlong s (by omega) hs2, hpm_at s (by omega) hs2, hnm_at s (by omega) hs2]
    simp only [show j ≤ s + 3 * C.n by omega, ↓reduceIte]
    rw [C.longOut_of_next_le_N (hpm := fun a => hpm_no s a (by omega)) (hb := by omega)]
    have hpa : C.perAt (shiftBy s x) (j - s - C.n) = shiftBy s p := by
      simpa [show (j - C.n) - s = j - s - C.n by ring] using hperAt_at s (j - C.n) (by omega) le_rfl
    have harg : j - s - D.N - 1 + s = j - D.N - 1 := by ring
    simp only [hpa, C.hφ₀_sh p hp s, shiftBy_apply, harg]
    congr 1
    omega

/-- Evaluation of `C.codeFun x` on a left half-infinite gap `(-∞, j)` (`j` leftmost marker). -/
private theorem codeFun_leftGap (C : KriegerCoder D) {x : ℤ → A} (hx : x ∈ X) {j : ℤ}
    (hFj : C.F (shiftBy j x)) (hno : ∀ t : ℤ, t < j → ¬ C.F (shiftBy t x)) :
    ∃ p ∈ perSet X C.n,
      (∀ s : ℤ, s ≤ j → x s = p s) ∧
      (∀ s : ℤ, s < j - D.N → C.codeFun x s = C.φ₀ p s) ∧
      (∀ s : ℤ, (hs1 : j - D.N ≤ s) → (hs2 : s < j) →
        C.codeFun x s =
          (D.bridge (C.φ₀ p (j - D.N - 1)) (D.m[0]'D.hm_closed.choose))[
            (s - (j - D.N)).toNat]'(by rw [D.hblen]; omega)) := by
  have hn_base := C.hn_base
  have hN1 := D.hN1
  have hIn : ∀ t : ℤ, t ≤ j - C.n → inPerNbhd X C.n (shiftBy t x) := fun t ht =>
    C.inPerNbhd_of_no_marker hx t fun s _ hs2 => hno s (by omega)
  rcases hIn (j - C.n) le_rfl with ⟨p₀, hp₀, hUK₀⟩
  let p : ℤ → A := shiftBy (-(j - C.n)) p₀
  have hp : p ∈ perSet X C.n := mem_perSet_shiftBy hp₀ (-(j - C.n))
  have hUKp : ∀ t : ℤ, t ≤ j - C.n → agreeK C.n (shiftBy t p) (shiftBy t x) := by
    intro t ht
    rcases C.agreeK_interval ht (fun r _ hr2 => hIn r hr2) with ⟨p', hp', hUK'⟩
    have heq : p' = p := by
      have h1 := hUK' (j - C.n) ht le_rfl
      have h2 : agreeK C.n (shiftBy (j - C.n) p) (shiftBy (j - C.n) x) := by
        simpa [p, shiftBy_shiftBy] using hUK₀
      have heq_sh := C.agreeK_unique (mem_perSet_shiftBy hp' _) (mem_perSet_shiftBy hp _) h1 h2
      have := congrArg (shiftBy (-(j - C.n))) heq_sh
      simpa [shiftBy_shiftBy] using this
    rw [← heq]
    exact hUK' t le_rfl ht
  have hxp : ∀ s : ℤ, s ≤ j → x s = p s := by
    have hK := perRadius_ge C.n
    intro s hs
    by_cases h1 : s ≤ j - C.n
    · have h := agreeK_apply (hUKp s h1) (d := 0) (by omega) (by omega)
      simpa [shiftBy_apply] using h
    · have h := agreeK_apply (hUKp (j - C.n) le_rfl) (d := s - (j - C.n)) (by omega) (by omega)
      simpa [shiftBy_apply] using h
  have hperAt_at : ∀ s t : ℤ, t ≤ j - C.n → C.perAt (shiftBy s x) (t - s) = shiftBy s p := by
    intro s t ht
    refine C.perAt_eq (mem_perSet_shiftBy hp s) ?_
    rw [shiftBy_shiftBy (t - s) s p, shiftBy_shiftBy (t - s) s x, sub_add_cancel]
    exact hUKp t ht
  have hnm_at : ∀ s : ℤ, s < j →
      C.nextMarker (shiftBy s x) = if j ≤ s + 3 * C.n then some (j - s) else none := by
    intro s hs
    split_ifs with h
    · exact C.nextMarker_eq_some hs h hFj fun t _ ht2 => hno t ht2
    · exact C.nextMarker_eq_none fun t _ ht2 => hno t (by omega)
  refine ⟨p, hp, hxp, ?_, ?_⟩
  · intro s hs
    have hpm := C.prevMarker_eq_none (x := x) (s := s) fun t _ ht2 => hno t (by omega)
    have hnm_no : ∀ b, (if j ≤ s + 3 * C.n then some (j - s) else none) = some b →
        ¬ (1 ≤ b ∧ b ≤ D.N) := by
      intro b hb
      split_ifs at hb
      have := Option.some.inj hb
      omega
    dsimp only [codeFun]
    rw [C.localOut_eq_longOut (by simp [hpm]), hpm, hnm_at s (by omega),
      C.longOut_interior (hpm := by simp) (hnm := hnm_no)]
    set d := C.interiorOffset none (if j ≤ s + 3 * C.n then some (j - s) else none)
    have hd : s + d ≤ j - C.n := by
      dsimp only [d, interiorOffset]
      by_cases h2 : j ≤ s + 3 * C.n
      · simp only [h2, ↓reduceIte, Option.bind_some, Option.bind_none, Option.getD_none]
        split_ifs <;> simp <;> omega
      · simp only [h2, ↓reduceIte, Option.bind_none, Option.getD_none]
        omega
    have hpa : C.perAt (shiftBy s x) d = shiftBy s p := by
      simpa [show (s + d) - s = d by ring] using hperAt_at s (s + d) hd
    rw [hpa, C.hφ₀_sh p hp s]
    simp
  · intro s hs1 hs2
    have hpm := C.prevMarker_eq_none (x := x) (s := s) fun t _ ht2 => hno t (by omega)
    dsimp only [codeFun]
    rw [C.localOut_eq_longOut (by simp [hpm]), hpm, hnm_at s hs2]
    simp only [show j ≤ s + 3 * C.n by omega, ↓reduceIte]
    rw [C.longOut_of_next_le_N (hpm := by simp) (hb := by omega)]
    have hpa : C.perAt (shiftBy s x) (j - s - C.n) = shiftBy s p := by
      simpa [show (j - C.n) - s = j - s - C.n by ring] using hperAt_at s (j - C.n) le_rfl
    have harg : j - s - D.N - 1 + s = j - D.N - 1 := by ring
    simp only [hpa, C.hφ₀_sh p hp s, shiftBy_apply, harg]
    congr 1
    omega

/-- Evaluation of `C.codeFun x` on a right half-infinite gap `[i, +∞)` (`i` rightmost marker). -/
private theorem codeFun_rightGap (C : KriegerCoder D) {x : ℤ → A} (hx : x ∈ X) {i : ℤ}
    (hFi : C.F (shiftBy i x)) (hno : ∀ t : ℤ, i < t → ¬ C.F (shiftBy t x)) :
    ∃ p ∈ perSet X C.n,
      (∀ s : ℤ, i ≤ s → x s = p s) ∧
      (∀ s : ℤ, (hs1 : i ≤ s) → (hs2 : s < i + D.m.length) →
        C.codeFun x s = D.m[(s - i).toNat]'(by omega)) ∧
      (∀ s : ℤ, (hs1 : i + D.m.length ≤ s) → (hs2 : s < i + D.m.length + D.N) →
        C.codeFun x s =
          (D.bridge (D.m[D.m.length - 1]'(by have := D.hm_closed.choose; omega))
            (C.φ₀ p (i + D.m.length + D.N)))[(s - (i + D.m.length)).toNat]'(by
              rw [D.hblen]; omega)) ∧
      (∀ s : ℤ, i + D.m.length + D.N ≤ s → C.codeFun x s = C.φ₀ p s) := by
  have hn_base := C.hn_base
  have hLm_pos := D.hm_closed.choose
  have hN1 := D.hN1
  have hIn : ∀ t : ℤ, i + C.n ≤ t → inPerNbhd X C.n (shiftBy t x) := fun t ht =>
    C.inPerNbhd_of_no_marker hx t fun s hs1 _ => hno s (by omega)
  rcases hIn (i + C.n) le_rfl with ⟨p₀, hp₀, hUK₀⟩
  let p : ℤ → A := shiftBy (-(i + C.n)) p₀
  have hp : p ∈ perSet X C.n := mem_perSet_shiftBy hp₀ (-(i + C.n))
  have hUKp : ∀ t : ℤ, i + C.n ≤ t → agreeK C.n (shiftBy t p) (shiftBy t x) := by
    intro t ht
    rcases C.agreeK_interval ht (fun r hr1 _ => hIn r hr1) with ⟨p', hp', hUK'⟩
    have heq : p' = p := by
      have h1 := hUK' (i + C.n) le_rfl ht
      have h2 : agreeK C.n (shiftBy (i + C.n) p) (shiftBy (i + C.n) x) := by
        simpa [p, shiftBy_shiftBy] using hUK₀
      have heq_sh := C.agreeK_unique (mem_perSet_shiftBy hp' _) (mem_perSet_shiftBy hp _) h1 h2
      have := congrArg (shiftBy (-(i + C.n))) heq_sh
      simpa [shiftBy_shiftBy] using this
    rw [← heq]
    exact hUK' t ht le_rfl
  have hxp : ∀ s : ℤ, i ≤ s → x s = p s := by
    have hK := perRadius_ge C.n
    intro s hs
    by_cases h1 : i + C.n ≤ s
    · have h := agreeK_apply (hUKp s h1) (d := 0) (by omega) (by omega)
      simpa [shiftBy_apply] using h
    · have h := agreeK_apply (hUKp (i + C.n) le_rfl) (d := s - (i + C.n)) (by omega) (by omega)
      simpa [shiftBy_apply] using h
  have hperAt_at : ∀ s t : ℤ, i + C.n ≤ t → C.perAt (shiftBy s x) (t - s) = shiftBy s p := by
    intro s t ht
    refine C.perAt_eq (mem_perSet_shiftBy hp s) ?_
    rw [shiftBy_shiftBy (t - s) s p, shiftBy_shiftBy (t - s) s x, sub_add_cancel]
    exact hUKp t ht
  have hpm_at : ∀ s : ℤ, i ≤ s →
      C.prevMarker (shiftBy s x) = if s - 3 * C.n ≤ i then some (i - s) else none := by
    intro s hs
    split_ifs with h
    · exact C.prevMarker_eq_some h hs hFi fun t ht1 _ => hno t ht1
    · exact C.prevMarker_eq_none fun t ht1 _ => hno t (by omega)
  refine ⟨p, hp, hxp, ?_, ?_, ?_⟩
  · intro s hs1 hs2
    have hnm := C.nextMarker_eq_none (x := x) (s := s) fun t ht1 _ => hno t (by omega)
    dsimp only [codeFun]
    rw [C.localOut_eq_longOut (by simp [hnm]), hpm_at s hs1, hnm]
    simp only [show s - 3 * C.n ≤ i by omega, ↓reduceIte]
    rw [C.longOut_of_prev_lt_m _ (by omega)]
    congr 1
    omega
  · intro s hs1 hs2
    have hnm := C.nextMarker_eq_none (x := x) (s := s) fun t ht1 _ => hno t (by omega)
    dsimp only [codeFun]
    rw [C.localOut_eq_longOut (by simp [hnm]), hpm_at s (by omega), hnm]
    simp only [show s - 3 * C.n ≤ i by omega, ↓reduceIte]
    rw [C.longOut_of_prev_lt_bridge _ (by omega) (by omega)]
    have hpa : C.perAt (shiftBy s x) (i - s + C.n) = shiftBy s p := by
      simpa [show (i + C.n) - s = i - s + C.n by ring] using hperAt_at s (i + C.n) le_rfl
    have harg : i - s + D.m.length + D.N + s = i + D.m.length + D.N := by ring
    simp only [hpa, C.hφ₀_sh p hp s, shiftBy_apply, harg]
    congr 1
    omega
  · intro s hs
    have hnm := C.nextMarker_eq_none (x := x) (s := s) fun t ht1 _ => hno t (by omega)
    have hpm_no : ∀ a, (if s - 3 * C.n ≤ i then some (i - s) else none) = some a →
        ¬ -a < D.m.length + D.N := by
      intro a ha
      split_ifs at ha
      have := Option.some.inj ha
      omega
    dsimp only [codeFun]
    rw [C.localOut_eq_longOut (by simp [hnm]), hpm_at s (by omega), hnm,
      C.longOut_interior (hpm := hpm_no) (hnm := by simp)]
    set d := C.interiorOffset (if s - 3 * C.n ≤ i then some (i - s) else none) none
    have hd : i + C.n ≤ s + d := by
      dsimp only [d, interiorOffset]
      by_cases h1 : s - 3 * C.n ≤ i
      · simp only [h1, ↓reduceIte, Option.bind_some, Option.bind_none, Option.getD_none]
        split_ifs <;> simp <;> omega
      · simp only [h1, ↓reduceIte, Option.bind_none, Option.getD_none]
        omega
    have hpa : C.perAt (shiftBy s x) d = shiftBy s p := by
      simpa [show (s + d) - s = d by ring] using hperAt_at s (s + d) hd
    rw [hpa, C.hφ₀_sh p hp s]
    simp

/-- Every coordinate `s : ℤ` of `x` falls into one of the five marker-gap regimes:
markerless, short gap, long gap, left half-infinite gap, or right half-infinite gap. -/
private theorem gap_cases (C : KriegerCoder D) (x : ℤ → A) (s : ℤ) :
    (∀ t : ℤ, ¬ C.F (shiftBy t x)) ∨
    (∃ i j : ℤ, i ≤ s ∧ s < j ∧ j - i < 3 * C.n ∧ C.F (shiftBy i x) ∧ C.F (shiftBy j x) ∧
      ∀ t, i < t → t < j → ¬ C.F (shiftBy t x)) ∨
    (∃ i j : ℤ, i ≤ s ∧ s < j ∧ 3 * C.n ≤ j - i ∧ C.F (shiftBy i x) ∧ C.F (shiftBy j x) ∧
      ∀ t, i < t → t < j → ¬ C.F (shiftBy t x)) ∨
    (∃ j : ℤ, s < j ∧ C.F (shiftBy j x) ∧ ∀ t, t < j → ¬ C.F (shiftBy t x)) ∨
    (∃ i : ℤ, i ≤ s ∧ C.F (shiftBy i x) ∧ ∀ t, i < t → ¬ C.F (shiftBy t x)) := by
  classical
  have hright :
      (∃ j : ℤ, s < j ∧ C.F (shiftBy j x) ∧ ∀ t, s < t → t < j → ¬ C.F (shiftBy t x)) ∨
      (∀ t : ℤ, s < t → ¬ C.F (shiftBy t x)) := by
    by_cases hR : ∃ j : ℤ, s < j ∧ C.F (shiftBy j x)
    · have hexR : ∃ d : ℕ, 1 ≤ d ∧ C.F (shiftBy (s + d) x) := by
        rcases hR with ⟨j, hj, hFj⟩
        refine ⟨(j - s).toNat, by omega, ?_⟩
        have hEq : s + ((j - s).toNat : ℤ) = j := by omega
        rwa [hEq]
      let j : ℤ := s + (Nat.find hexR : ℤ)
      refine Or.inl ⟨j, by have := (Nat.find_spec hexR).left; dsimp only [j]; omega,
        (Nat.find_spec hexR).right, fun t ht1 ht2 hFt => ?_⟩
      have hlt : (t - s).toNat < Nat.find hexR := by dsimp only [j] at ht2; omega
      have hEq : s + ((t - s).toNat : ℤ) = t := by omega
      exact Nat.find_min hexR hlt ⟨by omega, by rwa [hEq]⟩
    · push Not at hR
      exact Or.inr hR
  by_cases hL : ∃ i : ℤ, i ≤ s ∧ C.F (shiftBy i x)
  · have hexL : ∃ d : ℕ, C.F (shiftBy (s - d) x) := by
      rcases hL with ⟨i, hi, hFi⟩
      refine ⟨(s - i).toNat, ?_⟩
      have hEq : s - ((s - i).toNat : ℤ) = i := by omega
      rwa [hEq]
    let i : ℤ := s - (Nat.find hexL : ℤ)
    have hFi : C.F (shiftBy i x) := Nat.find_spec hexL
    have hnoL : ∀ t : ℤ, i < t → t ≤ s → ¬ C.F (shiftBy t x) := fun t ht1 ht2 hFt => by
      have hlt : (s - t).toNat < Nat.find hexL := by dsimp only [i] at ht1; omega
      have hEq : s - ((s - t).toNat : ℤ) = t := by omega
      exact Nat.find_min hexL hlt (by rwa [hEq])
    rcases hright with ⟨j, hj1, hFj, hnoR⟩ | hR
    · have hno : ∀ t : ℤ, i < t → t < j → ¬ C.F (shiftBy t x) := fun t ht1 ht2 =>
        if hts : t ≤ s then hnoL t ht1 hts else hnoR t (by omega) ht2
      by_cases hgap : j - i < 3 * C.n
      · exact Or.inr (Or.inl ⟨i, j, by dsimp only [i]; omega, hj1, hgap, hFi, hFj, hno⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨i, j, by dsimp only [i]; omega, hj1, by omega, hFi, hFj, hno⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by dsimp only [i]; omega, hFi, fun t ht =>
        if hts : t ≤ s then hnoL t ht hts else hR t (by omega)⟩)))
  · push Not at hL
    rcases hright with ⟨j, hj1, hFj, hnoR⟩ | hR
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj1, hFj, fun t ht =>
        if hts : t ≤ s then hL t hts else hnoR t (by omega) ht⟩)))
    · exact Or.inl fun t => if hts : t ≤ s then hL t hts else hR t (by omega)

/-- At every marker position `j`, the encoded sequence writes the marker word `D.m`. -/
private theorem marker_block (C : KriegerCoder D) {x : ℤ → A} (hx : x ∈ X) (j : ℤ)
    (hFj : C.F (shiftBy j x)) :
    block (C.codeFun x) j D.m.length = D.m := by
  have hn_base := C.hn_base
  rcases C.gap_cases x j with hnone | ⟨i, j', hi, hj', hgap, hFi, hFj', hno⟩ |
    ⟨i, j', hi, hj', hgap, hFi, hFj', hno⟩ | ⟨j', hj', _, hno⟩ | ⟨i, hi, hFi, hno⟩
  · exact (hnone j hFj).elim
  · have hij : i = j := by
      by_contra hne
      exact hno j (by omega) hj' hFj
    subst hij
    rcases C.codeFun_shortGap hx (by omega) hgap hFi hFj' hno with ⟨hLge, _, heval⟩
    have hsw := C.shortWord_spec hLge
      ⟨X.block_mem_language hx i (j' - i).toNat, length_block _ _ _⟩
    have h1 : block (C.codeFun x) i D.m.length =
        (C.shortWord (j' - i).toNat (block x i (j' - i).toNat)).take D.m.length := by
      apply List.ext_getElem
      · simp [hsw.left]
        omega
      · intro k hk₁ _
        have hk : k < D.m.length := by simpa using hk₁
        rw [getElem_block, List.getElem_take, heval (i + k) (by omega) (by omega)]
        congr 1
        omega
    exact h1.trans hsw.right.right.left
  · have hij : i = j := by
      by_contra hne
      exact hno j (by omega) hj' hFj
    subst hij
    rcases C.codeFun_longGap hx hgap hFi hFj' hno with ⟨_, _, _, hm_eq, _, _, _⟩
    apply List.ext_getElem
    · simp
    · intro k hk₁ _
      have hk : k < D.m.length := by simpa using hk₁
      rw [getElem_block, hm_eq (i + k) (by omega) (by omega)]
      congr 1
      omega
  · exact (hno j hj' hFj).elim
  · have hij : i = j := by
      by_contra hne
      exact hno j (by omega) hFj
    subst hij
    rcases C.codeFun_rightGap hx hFi hno with ⟨_, _, _, hm_eq, _, _⟩
    apply List.ext_getElem
    · simp
    · intro k hk₁ _
      have hk : k < D.m.length := by simpa using hk₁
      rw [getElem_block, hm_eq (i + k) (by omega) (by omega)]
      congr 1
      omega

/-- Every encoded sequence `C.codeFun x` (`x ∈ X`) lies in `markovShift T`. -/
private theorem codeFun_mem_markovShift (C : KriegerCoder D) {x : ℤ → A} (hx : x ∈ X) :
    C.codeFun x ∈ markovShift T := by
  have hLm_pos : 0 < D.m.length := D.hm_closed.choose
  have hN1 : 1 ≤ D.N := D.hN1
  have hn_base := C.hn_base
  have hmarker_0 : ∀ j : ℤ, C.F (shiftBy j x) → C.codeFun x j = D.m[0]'hLm_pos := fun j hFj => by
    have h := congrArg (fun l => l[0]?) (C.marker_block hx j hFj)
    rw [List.getElem?_eq_getElem (by rw [length_block]; exact hLm_pos),
      List.getElem?_eq_getElem hLm_pos, getElem_block] at h
    simpa using Option.some.inj h
  -- Shared transition check across a marker prefix followed by its outgoing mixing bridge.
  have hright_bridge : ∀ (i s : ℤ) (p : ℤ → A),
      i ≤ s → s < i + D.m.length + D.N →
      (∀ t : ℤ, (ht1 : i ≤ t) → (ht2 : t < i + D.m.length) →
        C.codeFun x t = D.m[(t - i).toNat]'(by omega)) →
      (∀ t : ℤ, (ht1 : i + D.m.length ≤ t) → (ht2 : t < i + D.m.length + D.N) →
        C.codeFun x t =
          (D.bridge (D.m[D.m.length - 1]'(by omega))
            (C.φ₀ p (i + D.m.length + D.N)))[(t - (i + D.m.length)).toNat]'(by
              rw [D.hblen]; omega)) →
      C.codeFun x (i + D.m.length + D.N) = C.φ₀ p (i + D.m.length + D.N) →
      T (C.codeFun x s) (C.codeFun x (s + 1)) := by
    intro i s p hi hs hm_eq hb1_eq hjoin
    by_cases h1 : s + 1 < i + D.m.length
    · rw [hm_eq s hi (by omega), hm_eq (s + 1) (by omega) h1]
      have hidx : (s + 1 - i).toNat = (s - i).toNat + 1 := by omega
      simpa [hidx] using D.hm_closed.choose_spec.left (s - i).toNat (by omega)
    · by_cases h2 : s < i + D.m.length
      · rw [hm_eq s hi h2, hb1_eq (s + 1) (by omega) (by omega)]
        have hidx1 : (s - i).toNat = D.m.length - 1 := by omega
        have hidx2 : (s + 1 - (i + D.m.length)).toNat = 0 := by omega
        simp only [hidx1, hidx2]
        exact bridge_first D _ _
      · by_cases h3 : s + 1 < i + D.m.length + D.N
        · rw [hb1_eq s (by omega) (by omega), hb1_eq (s + 1) (by omega) h3]
          have hidx : (s + 1 - (i + D.m.length)).toNat = (s - (i + D.m.length)).toNat + 1 := by
            omega
          simpa [hidx] using bridge_step D _ _ (k := (s - (i + D.m.length)).toNat) (by omega)
        · have harg : s + 1 = i + D.m.length + D.N := by omega
          rw [hb1_eq s (by omega) hs, harg, hjoin]
          have hidx : (s - (i + D.m.length)).toNat = D.N - 1 := by omega
          simp only [hidx]
          exact bridge_last D _ _
  -- Shared transition check across an incoming mixing bridge entering a marker at `j`.
  have hleft_bridge : ∀ (j s : ℤ) (p : ℤ → A),
      j - D.N - 1 ≤ s → s < j → C.F (shiftBy j x) →
      C.codeFun x (j - D.N - 1) = C.φ₀ p (j - D.N - 1) →
      (∀ t : ℤ, (ht1 : j - D.N ≤ t) → (ht2 : t < j) →
        C.codeFun x t =
          (D.bridge (C.φ₀ p (j - D.N - 1)) (D.m[0]'hLm_pos))[(t - (j - D.N)).toNat]'(by
            rw [D.hblen]; omega)) →
      T (C.codeFun x s) (C.codeFun x (s + 1)) := by
    intro j s p hs1 hj hFj hjoin hb2_eq
    by_cases h2 : s < j - D.N
    · have harg : s = j - D.N - 1 := by omega
      rw [harg, hjoin, hb2_eq (j - D.N - 1 + 1) (by omega) (by omega)]
      have hidx : (j - D.N - 1 + 1 - (j - D.N)).toNat = 0 := by omega
      simp only [hidx]
      exact bridge_first D _ _
    · by_cases h3 : s + 1 < j
      · rw [hb2_eq s (by omega) hj, hb2_eq (s + 1) (by omega) h3]
        have hidx : (s + 1 - (j - D.N)).toNat = (s - (j - D.N)).toNat + 1 := by omega
        simpa [hidx] using bridge_step D _ _ (k := (s - (j - D.N)).toNat) (by omega)
      · rw [hb2_eq s (by omega) hj, show s + 1 = j by omega, hmarker_0 j hFj]
        have hidx : (s - (j - D.N)).toNat = D.N - 1 := by omega
        simp only [hidx]
        exact bridge_last D _ _
  rw [mem_markovShift]
  intro s
  rcases C.gap_cases x s with hnone | ⟨i, j, hi, hj, hgap, hFi, hFj, hno⟩ |
    ⟨i, j, hi, hj, hgap, hFi, hFj, hno⟩ | ⟨j, hj, hFj, hno⟩ | ⟨i, hi, hFi, hno⟩
  · rcases C.codeFun_markerless hx hnone with ⟨hp, heval⟩
    rw [heval s, heval (s + 1)]
    exact (mem_markovShift.mp (C.hφ₀_mem x hp)) s
  · rcases C.codeFun_shortGap hx (by omega) hgap hFi hFj hno with ⟨hLge, hlen, heval⟩
    have hsw := C.shortWord_spec hLge
      ⟨X.block_mem_language hx i (j - i).toNat, length_block _ _ _⟩
    rw [heval s hi hj]
    by_cases hlast : s + 1 < j
    · rw [heval (s + 1) (by omega) hlast]
      have hidx : (s + 1 - i).toNat = (s - i).toNat + 1 := by omega
      simpa [hidx] using hsw.right.left (s - i).toNat (by rw [hlen]; omega)
    · have hsj : s + 1 = j := by omega
      rw [hsj, hmarker_0 j hFj]
      have hidx : (s - i).toNat =
          (C.shortWord (j - i).toNat (block x i (j - i).toNat)).length - 1 := by
        rw [hlen]
        omega
      simpa [hidx] using hsw.right.right.right.right.choose_spec
  · rcases C.codeFun_longGap hx hgap hFi hFj hno with ⟨p, hp, _, hm_eq, hb1_eq, hp_eq, hb2_eq⟩
    by_cases h1 : s < i + D.m.length + D.N
    · exact hright_bridge i s p hi h1 hm_eq hb1_eq (hp_eq _ le_rfl (by omega))
    · by_cases h2 : s + 1 < j - D.N
      · rw [hp_eq s (by omega) (by omega), hp_eq (s + 1) (by omega) h2]
        exact (mem_markovShift.mp (C.hφ₀_mem p hp)) s
      · exact hleft_bridge j s p (by omega) hj hFj (hp_eq _ (by omega) (by omega)) hb2_eq
  · rcases C.codeFun_leftGap hx hFj hno with ⟨p, hp, _, hp_eq, hb2_eq⟩
    by_cases h1 : s + 1 < j - D.N
    · rw [hp_eq s (by omega), hp_eq (s + 1) h1]
      exact (mem_markovShift.mp (C.hφ₀_mem p hp)) s
    · exact hleft_bridge j s p (by omega) hj hFj (hp_eq _ (by omega)) hb2_eq
  · rcases C.codeFun_rightGap hx hFi hno with ⟨p, hp, _, hm_eq, hb1_eq, hp_eq⟩
    by_cases h1 : s < i + D.m.length + D.N
    · exact hright_bridge i s p hi h1 hm_eq hb1_eq (hp_eq _ le_rfl)
    · rw [hp_eq s (by omega), hp_eq (s + 1) (by omega)]
      exact (mem_markovShift.mp (C.hφ₀_mem p hp)) s

/-- **Marker recovery**: `D.m` appears in `C.codeFun x` at position `s` if and only if `s` is an
actual marker position of `x`. -/
private theorem marker_recovery (C : KriegerCoder D) {x : ℤ → A} (hx : x ∈ X) (s : ℤ) :
    block (C.codeFun x) s D.m.length = D.m ↔ C.F (shiftBy s x) := by
  have hn_base := C.hn_base
  have hoffL := D.hoffL
  have hoffU := D.hoffU
  have hoffR := D.hoffR
  have ha_len := D.ha_len
  refine ⟨fun hblk => ?_, C.marker_block hx s⟩
  by_contra hnotF
  have hslice_m : ∀ {off len : ℕ} {w : List V}, off + len ≤ D.m.length →
      (D.m.drop off).take len = w → block (C.codeFun x) (s + off) len = w := by
    intro off len w hle heq
    have h1 := congrArg (fun l => (l.drop off).take len) hblk
    rw [block_drop, block_take, Nat.min_eq_left (by omega)] at h1
    exact h1.trans heq
  have h_aL := hslice_m (by omega) D.hm_aL
  have h_uR := hslice_m (by omega) D.hm_uR
  have h_aR := hslice_m (by omega) D.hm_aR
  have hN_offU : D.N ≤ D.offU := by omega
  have hN_end : D.offU + D.R * D.u.length + D.N ≤ D.m.length := by omega
  have hper_contra : ∀ (p : ℤ → A), p ∈ perSet X C.n →
      (∀ k < D.R * D.u.length, C.codeFun x (s + D.offU + k) = C.φ₀ p (s + D.offU + k)) →
      ∀ (sa : ℤ), block (C.codeFun x) sa D.a.length = D.a →
      (∀ k < D.a.length, C.codeFun x (sa + k) = C.φ₀ p (sa + k)) → False := by
    intro p hp hu_eq sa ha_blk ha_eq
    rcases hp.right with ⟨q, _, _, hlp⟩
    have huR_p : block (C.φ₀ p) (s + D.offU) (D.R * D.u.length) =
        (List.replicate D.R D.u).flatten :=
      ((block_eq_iff _ _ _ _ _).mpr fun k hk => (hu_eq k hk).symm).trans h_uR
    have ha_p : block (C.φ₀ p) sa D.a.length = D.a :=
      ((block_eq_iff _ _ _ _ _).mpr fun k hk => (ha_eq k hk).symm).trans ha_blk
    exact not_uR_and_a_in_periodic D (C.hφ₀_lp p hp q hlp) (C.hφ₀_safe p hp q hlp) huR_p ha_p
  rcases C.gap_cases x s with hnone | ⟨i, j, hi, hj, hgap, hFi, hFj, hno⟩ |
    ⟨i, j, hi, hj, hgap, hFi, hFj, hno⟩ | ⟨j, hj, hFj, hno⟩ | ⟨i, hi, hFi, hno⟩
  · rcases C.codeFun_markerless hx hnone with ⟨hp, heval⟩
    exact hper_contra x hp (fun _ _ => heval _) (s + D.offL) h_aL (fun _ _ => heval _)
  · have his : i < s := lt_of_le_of_ne hi fun heq => hnotF (heq ▸ hFi)
    have h1 : i + D.m.length ≤ s :=
      isUnbordered_no_overlap D.hm_unbordered (C.marker_block hx i hFi) hblk his
    have h2 : s + D.m.length ≤ j :=
      isUnbordered_no_overlap D.hm_unbordered hblk (C.marker_block hx j hFj) hj
    rcases C.codeFun_shortGap hx (by omega) hgap hFi hFj hno with ⟨hLge, hlen, heval⟩
    let L := (j - i).toNat
    have hpad : C.pad = D.m.length + 2 * D.N := rfl
    have hsw := C.shortWord_spec hLge ⟨X.block_mem_language hx i L, length_block _ _ _⟩
    have hcMem := C.henc_mem L hLge (block x i L) ⟨X.block_mem_language hx i L, length_block _ _ _⟩
    rcases D.hcode_mem (by omega : D.D * D.D ≤ L - C.pad) _ hcMem with ⟨hclen, _, _, hc_noU⟩
    let M := D.D + 1 + D.a.length
    have hMle : M ≤ D.R * D.u.length := le_trans (le_max_right _ _) D.hR_large
    let offC : ℕ := (s + D.offU - (i + D.m.length + D.N)).toNat
    have hoffC_le : offC + M ≤ (C.encode L (block x i L)).length := by
      rw [hclen]
      dsimp only [offC, M, L]
      omega
    have hslice : ((C.encode L (block x i L)).drop offC).take M =
        block (C.codeFun x) (s + D.offU) M := by
      apply List.ext_getElem
      · simp
        omega
      · intro k hk₁ _
        have hk : k < M := (by simpa using hk₁ : k < M ∧ _).left
        rw [List.getElem_take, List.getElem_drop, getElem_block]
        have hlt_sw : D.m.length + D.N + (offC + k) < (C.shortWord L (block x i L)).length := by
          rw [hlen]
          dsimp only [L, offC]
          omega
        have hfrom_sw : (C.encode L (block x i L))[offC + k]'(by omega) =
            (C.shortWord L (block x i L))[(D.m.length + D.N) + (offC + k)]'hlt_sw := by
          have hget := congrArg (fun l => l[offC + k]?) hsw.right.right.right.left
          have hltL : offC + k < L - C.pad := by omega
          rw [List.getElem?_take_of_lt hltL, List.getElem?_drop] at hget
          have hlt_enc : offC + k < (C.encode L (block x i L)).length := by omega
          rw [List.getElem?_eq_getElem hlt_sw, List.getElem?_eq_getElem hlt_enc] at hget
          exact (Option.some.inj hget).symm
        rw [hfrom_sw, heval (s + D.offU + k) (by omega) (by omega)]
        congr 1
        dsimp only [offC]
        omega
    exact hc_noU offC hoffC_le (hslice.symm ▸ occursIn_periodicSeq_of_block_eq_uR D hMle h_uR)
  · have his : i < s := lt_of_le_of_ne hi fun heq => hnotF (heq ▸ hFi)
    have h1 : i + D.m.length ≤ s :=
      isUnbordered_no_overlap D.hm_unbordered (C.marker_block hx i hFi) hblk his
    have h2 : s + D.m.length ≤ j :=
      isUnbordered_no_overlap D.hm_unbordered hblk (C.marker_block hx j hFj) hj
    rcases C.codeFun_longGap hx hgap hFi hFj hno with ⟨p, hp, _, _, _, hp_eq, _⟩
    by_cases hL_in : i + D.m.length + D.N ≤ s + D.offL
    · exact hper_contra p hp (fun _ _ => hp_eq _ (by omega) (by omega))
        (s + D.offL) h_aL (fun _ _ => hp_eq _ (by omega) (by omega))
    · exact hper_contra p hp (fun _ _ => hp_eq _ (by omega) (by omega))
        (s + D.offR) h_aR (fun _ _ => hp_eq _ (by omega) (by omega))
  · have h2 : s + D.m.length ≤ j :=
      isUnbordered_no_overlap D.hm_unbordered hblk (C.marker_block hx j hFj) hj
    rcases C.codeFun_leftGap hx hFj hno with ⟨p, hp, _, hp_eq, _⟩
    exact hper_contra p hp (fun _ _ => hp_eq _ (by omega))
      (s + D.offL) h_aL (fun _ _ => hp_eq _ (by omega))
  · have his : i < s := lt_of_le_of_ne hi fun heq => hnotF (heq ▸ hFi)
    have h1 : i + D.m.length ≤ s :=
      isUnbordered_no_overlap D.hm_unbordered (C.marker_block hx i hFi) hblk his
    rcases C.codeFun_rightGap hx hFi hno with ⟨p, hp, _, _, _, hp_eq⟩
    exact hper_contra p hp (fun _ _ => hp_eq _ (by omega))
      (s + D.offR) h_aR (fun _ _ => hp_eq _ (by omega))

/-- `C.codeFun` defines an injective sliding block code from `X` into `markovShift T`. -/
private theorem embeds_markovShift (C : KriegerCoder D) : X.Embeds (markovShift T) := by
  have hn_base := C.hn_base
  let φ : ShiftHom X (markovShift T) :=
    { toFun := fun x => ⟨C.codeFun x.val, C.codeFun_mem_markovShift x.property⟩
      isSlidingBlockCode' := ⟨C.windowRadius, C.windowRadius, fun x y i j hblk => by
        have hlen : C.windowRadius + C.windowRadius + 1 = 2 * C.windowRadius + 1 := by omega
        rw [hlen] at hblk
        apply C.localOut_window
        rw [block_shiftBy, block_shiftBy]
        have hi : -(C.windowRadius : ℤ) + i = i - C.windowRadius := by omega
        have hj : -(C.windowRadius : ℤ) + j = j - C.windowRadius := by omega
        rwa [hi, hj]⟩ }
  refine ⟨φ, fun x₁ x₂ heq => Subtype.ext ?_⟩
  have hφeq : C.codeFun x₁.val = C.codeFun x₂.val := congrArg Subtype.val heq
  have hF_iff : ∀ t : ℤ, C.F (shiftBy t x₁.val) ↔ C.F (shiftBy t x₂.val) := fun t => by
    rw [← C.marker_recovery x₁.property t, ← C.marker_recovery x₂.property t, hφeq]
  have hper_decode : ∀ {p₁ p₂ : ℤ → A}, p₁ ∈ perSet X C.n → p₂ ∈ perSet X C.n → ∀ a : ℤ,
      (∀ t : ℤ, a ≤ t → t < a + 2 * C.n → C.φ₀ p₁ t = C.φ₀ p₂ t) → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ a hag
    rcases hp₁.right with ⟨q₁, _, hq₁n, hlp₁⟩
    rcases hp₂.right with ⟨q₂, _, hq₂n, hlp₂⟩
    have hy₁ := C.hφ₀_lp p₁ hp₁ q₁ hlp₁
    have hy₂ := C.hφ₀_lp p₂ hp₂ q₂ hlp₂
    have hblk : block (C.φ₀ p₁) a (q₁ + q₂) = block (C.φ₀ p₂) a (q₁ + q₂) := by
      rw [block_eq_iff]
      intro k hk
      exact hag (a + k) (by omega) (by omega)
    exact C.hφ₀_inj hp₁ hp₂ (isPeriodic_eq_of_block_eq_add hy₁.left hy₂.left a hblk)
  funext s
  rcases C.gap_cases x₁.val s with hnone | ⟨i, j, hi, hj, hgap, hFi, hFj, hno⟩ |
    ⟨i, j, hi, hj, hgap, hFi, hFj, hno⟩ | ⟨j, hj, hFj, hno⟩ | ⟨i, hi, hFi, hno⟩
  · have hnone₂ : ∀ t, ¬ C.F (shiftBy t x₂.val) := fun t => mt (hF_iff t).mpr (hnone t)
    rcases C.codeFun_markerless x₁.property hnone with ⟨hp₁, he₁⟩
    rcases C.codeFun_markerless x₂.property hnone₂ with ⟨hp₂, he₂⟩
    have h12 : x₁.val = x₂.val :=
      C.hφ₀_inj hp₁ hp₂ (funext fun t => (he₁ t).symm.trans ((congrFun hφeq t).trans (he₂ t)))
    exact congrFun h12 s
  · have hFi₂ := (hF_iff i).mp hFi
    have hFj₂ := (hF_iff j).mp hFj
    have hno₂ : ∀ t, i < t → t < j → ¬ C.F (shiftBy t x₂.val) := fun t h1 h2 =>
      mt (hF_iff t).mpr (hno t h1 h2)
    rcases C.codeFun_shortGap x₁.property (by omega) hgap hFi hFj hno with ⟨hLge, hlen₁, he₁⟩
    rcases C.codeFun_shortGap x₂.property (by omega) hgap hFi₂ hFj₂ hno₂ with ⟨_, hlen₂, he₂⟩
    let L := (j - i).toNat
    have hsw_eq : C.shortWord L (block x₁.val i L) = C.shortWord L (block x₂.val i L) := by
      apply List.ext_getElem (hlen₁.trans hlen₂.symm)
      intro k hk₁ _
      have hk : k < L := by dsimp only [L]; rw [← hlen₁]; exact hk₁
      have h1 := he₁ (i + k) (by omega) (by omega)
      have h2 := he₂ (i + k) (by omega) (by omega)
      have h3 : C.codeFun x₁.val (i + k) = C.codeFun x₂.val (i + k) := congrFun hφeq (i + k)
      have hk' : (i + k - i).toNat = k := by omega
      simpa [hk'] using h1.symm.trans (h3.trans h2)
    have hsw₁ := C.shortWord_spec hLge ⟨X.block_mem_language x₁.property i L, length_block _ _ _⟩
    have hsw₂ := C.shortWord_spec hLge ⟨X.block_mem_language x₂.property i L, length_block _ _ _⟩
    have henc_eq : C.encode L (block x₁.val i L) = C.encode L (block x₂.val i L) := by
      rw [← hsw₁.right.right.right.left, ← hsw₂.right.right.right.left, hsw_eq]
    have hblk_eq : block x₁.val i L = block x₂.val i L :=
      C.henc_inj L hLge ⟨X.block_mem_language x₁.property i L, length_block _ _ _⟩
        ⟨X.block_mem_language x₂.property i L, length_block _ _ _⟩ henc_eq
    have hcoord := (block_eq_iff x₁.val x₂.val i i L).mp hblk_eq (s - i).toNat
      (by dsimp only [L]; omega)
    have hs_eq : i + ((s - i).toNat : ℤ) = s := by omega
    rwa [hs_eq] at hcoord
  · have hFi₂ := (hF_iff i).mp hFi
    have hFj₂ := (hF_iff j).mp hFj
    have hno₂ : ∀ t, i < t → t < j → ¬ C.F (shiftBy t x₂.val) := fun t h1 h2 =>
      mt (hF_iff t).mpr (hno t h1 h2)
    rcases C.codeFun_longGap x₁.property hgap hFi hFj hno with ⟨p₁, hp₁, hx₁p, _, _, hp₁_eq, _⟩
    rcases C.codeFun_longGap x₂.property hgap hFi₂ hFj₂ hno₂ with ⟨p₂, hp₂, hx₂p, _, _, hp₂_eq, _⟩
    have hp12 : p₁ = p₂ := hper_decode hp₁ hp₂ (i + D.m.length + D.N) fun t ht1 ht2 => by
      have hlt : t < j - D.N := by omega
      exact (hp₁_eq t ht1 hlt).symm.trans ((congrFun hφeq t).trans (hp₂_eq t ht1 hlt))
    rw [hx₁p s hi hj.le, hx₂p s hi hj.le, hp12]
  · have hFj₂ := (hF_iff j).mp hFj
    have hno₂ : ∀ t, t < j → ¬ C.F (shiftBy t x₂.val) := fun t h1 => mt (hF_iff t).mpr (hno t h1)
    rcases C.codeFun_leftGap x₁.property hFj hno with ⟨p₁, hp₁, hx₁p, hp₁_eq, _⟩
    rcases C.codeFun_leftGap x₂.property hFj₂ hno₂ with ⟨p₂, hp₂, hx₂p, hp₂_eq, _⟩
    have hp12 : p₁ = p₂ := hper_decode hp₁ hp₂ (j - D.N - 2 * C.n) fun t ht1 ht2 =>
      (hp₁_eq t (by omega)).symm.trans ((congrFun hφeq t).trans (hp₂_eq t (by omega)))
    rw [hx₁p s hj.le, hx₂p s hj.le, hp12]
  · have hFi₂ := (hF_iff i).mp hFi
    have hno₂ : ∀ t, i < t → ¬ C.F (shiftBy t x₂.val) := fun t h1 => mt (hF_iff t).mpr (hno t h1)
    rcases C.codeFun_rightGap x₁.property hFi hno with ⟨p₁, hp₁, hx₁p, _, _, hp₁_eq⟩
    rcases C.codeFun_rightGap x₂.property hFi₂ hno₂ with ⟨p₂, hp₂, hx₂p, _, _, hp₂_eq⟩
    have hp12 : p₁ = p₂ := hper_decode hp₁ hp₂ (i + D.m.length + D.N) fun t ht1 _ =>
      (hp₁_eq t ht1).symm.trans ((congrFun hφeq t).trans (hp₂_eq t ht1))
    rw [hx₁p s hi, hx₂p s hi, hp12]

end KriegerCoder

end KriegerSufficiency

public section

/-- **Krieger's Embedding Theorem** ([Krieger 1982, Theorem 3][Krieger1982];
[Lind and Marcus, Theorem 10.1.1][LindMarcus1995]): a subshift `X` over a finite alphabet
embeds properly into a mixing shift of finite type `Y` over a finite alphabet if and only if
`X.topEntropy < Y.topEntropy` and for every `p ≥ 1`,
`X.leastPeriodCount p ≤ Y.leastPeriodCount p`. -/
theorem Subshift.properlyEmbeds_iff_of_isMixing_isSFT {A B : Type*} [Finite A] [Finite B]
    (X : Subshift A) (Y : Subshift B) (hMix : Y.IsMixing) (hSFT : Y.IsSFT) :
    X.ProperlyEmbeds Y ↔
      X.topEntropy < Y.topEntropy ∧
        ∀ p : ℕ, 1 ≤ p → X.leastPeriodCount p ≤ Y.leastPeriodCount p := by
  constructor
  · exact X.properlyEmbeds_imp_of_isMixing_isSFT hMix hSFT
  · rintro ⟨hEnt, hPer⟩
    by_cases hXne : (X : Set (ℤ → A)).Nonempty
    · rcases Y.exists_equiv_essential_markovShift hSFT with ⟨V, hVfin, T, hEss, ⟨e⟩⟩
      have hMixT : (markovShift T).IsMixing := e.isMixing_iff.mp hMix
      have hEntT : X.topEntropy < (markovShift T).topEntropy := e.topEntropy_eq ▸ hEnt
      have hPerT : ∀ p : ℕ, 1 ≤ p → X.leastPeriodCount p ≤ (markovShift T).leastPeriodCount p :=
        fun p hp => e.leastPeriodCount_eq p ▸ hPer p hp
      rcases exists_markerCodeData hEss hMixT hXne hEntT with ⟨D⟩
      rcases exists_kriegerCoder D hXne hPerT with ⟨C⟩
      rcases C.embeds_markovShift with ⟨f, hinj⟩
      have hnsurj : ¬ Function.Surjective f := by
        intro hsurj
        rcases f.exists_equiv_image_of_injective hinj with ⟨ef⟩
        have him : f.image = markovShift T := by
          ext y
          rw [f.mem_image]
          exact ⟨fun ⟨x, hx⟩ => hx ▸ (f x).property, fun hy =>
            let ⟨x, hx⟩ := hsurj ⟨y, hy⟩; ⟨x, congrArg Subtype.val hx⟩⟩
        have heq := ef.topEntropy_eq
        rw [him] at heq
        exact (ne_of_lt hEntT) heq
      exact (X.properlyEmbeds_iff_of_equiv e).mpr ⟨f, hinj, hnsurj⟩
    · have hXe : (X : Set (ℤ → A)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hXne
      have hYne : (Y : Set (ℤ → B)).Nonempty := by
        by_contra hYn
        have hYe : (Y : Set (ℤ → B)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hYn
        rw [(Subshift.topEntropy_eq_bot_iff X).mpr hXe,
          (Subshift.topEntropy_eq_bot_iff Y).mpr hYe] at hEnt
        exact lt_irrefl _ hEnt
      rcases hYne with ⟨y₀, hy₀⟩
      have hEmpty : ∀ x : X, False := fun x => by
        have : x.val ∈ (∅ : Set (ℤ → A)) := hXe ▸ x.property
        exact this
      refine ⟨⟨fun x => (hEmpty x).elim, ⟨0, 0, fun x => (hEmpty x).elim⟩⟩,
        fun x => (hEmpty x).elim, fun hsurj => ?_⟩
      rcases hsurj ⟨y₀, hy₀⟩ with ⟨x, _⟩
      exact hEmpty x

section BoundaryExample

/-- The reducible shift of finite type over `Fin 3` obtained as the disjoint union of the full
two-shift on `{0, 1}` with the isolated fixed point `2^∞`. -/
def fullTwoShiftWithFixedPoint : Subshift (Fin 3) :=
  markovShift fun a b : Fin 3 => (a.val < 2 ∧ b.val < 2) ∨ (a.val = 2 ∧ b.val = 2)

@[simp] theorem mem_fullTwoShiftWithFixedPoint {x : ℤ → Fin 3} :
    x ∈ fullTwoShiftWithFixedPoint ↔
      ∀ i : ℤ, ((x i).val < 2 ∧ (x (i + 1)).val < 2) ∨ ((x i).val = 2 ∧ (x (i + 1)).val = 2) := by
  rw [fullTwoShiftWithFixedPoint, mem_markovShift]

/-- **Boundary example for the mixing hypothesis** ([Béal and Perrin, Volume II, Chapter 10,
§12, Theorem 12.2, p. 503][BealPerrin1997]): `fullTwoShiftWithFixedPoint` is a reducible
(non-mixing) shift of finite type into which the full two-shift `fullShift (Fin 2)` embeds
properly with equal topological entropy `Real.log 2`, showing that the mixing target hypothesis
is essential for the necessity of strict entropy in Krieger's embedding theorem. -/
theorem fullTwoShift_properlyEmbeds_reducible_equal_entropy :
    fullTwoShiftWithFixedPoint.IsSFT ∧
    ¬ fullTwoShiftWithFixedPoint.IsMixing ∧
    (Subshift.fullShift (Fin 2)).ProperlyEmbeds fullTwoShiftWithFixedPoint ∧
    (Subshift.fullShift (Fin 2)).topEntropy = fullTwoShiftWithFixedPoint.topEntropy ∧
    (Subshift.fullShift (Fin 2)).topEntropy = ((Real.log 2 : ℝ) : WithBot ℝ) := by
  have hSFT : fullTwoShiftWithFixedPoint.IsSFT := markovShift_isSFT _
  have hfixed : (fun _ : ℤ => (2 : Fin 3)) ∈ fullTwoShiftWithFixedPoint := by
    rw [fullTwoShiftWithFixedPoint, mem_markovShift]
    intro _
    exact Or.inr ⟨rfl, rfl⟩
  have hzero : (fun _ : ℤ => (0 : Fin 3)) ∈ fullTwoShiftWithFixedPoint := by
    rw [fullTwoShiftWithFixedPoint, mem_markovShift]
    intro _
    exact Or.inl ⟨by omega, by omega⟩
  have hnotMix : ¬ fullTwoShiftWithFixedPoint.IsMixing := by
    intro hMix
    have h0 : [(0 : Fin 3)] ∈ fullTwoShiftWithFixedPoint.language :=
      ⟨fun _ => 0, hzero, 0, by simp [block]⟩
    have h2 : [(2 : Fin 3)] ∈ fullTwoShiftWithFixedPoint.language :=
      ⟨fun _ => 2, hfixed, 0, by simp [block]⟩
    rcases hMix [0] h0 [2] h2 with ⟨N, hN⟩
    rcases hN N le_rfl with ⟨w, _, hmem⟩
    let u : List (Fin 3) := [0] ++ w ++ [2]
    have hwalk : IsWalk (fun a b : Fin 3 => (a.val < 2 ∧ b.val < 2) ∨ (a.val = 2 ∧ b.val = 2)) u :=
      isWalk_of_mem_language_markovShift hmem
    have hall : ∀ k : ℕ, (hk : k < u.length) → (u[k]'hk).val < 2 := by
      intro k
      induction k with
      | zero =>
        intro hk
        simp [u]
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hwalk k hk
        rcases hstep with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · omega
    have hlast := hall (u.length - 1) (by simp [u])
    have hu_last : u[u.length - 1]'(by simp [u]) = 2 := by
      simp only [u]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hu_last] at hlast
    exact (by decide : ¬ ((2 : Fin 3).val < 2)) hlast
  let emb : ShiftHom (Subshift.fullShift (Fin 2)) fullTwoShiftWithFixedPoint :=
    ShiftHom.ofOneBlock Fin.castSucc fun x _ => by
      rw [fullTwoShiftWithFixedPoint, mem_markovShift]
      intro i
      exact Or.inl ⟨(x i).isLt, (x (i + 1)).isLt⟩
  have hemb_inj : Function.Injective emb := by
    intro x₁ x₂ h
    apply Subtype.ext
    funext i
    have hi := congrFun (congrArg Subtype.val h) i
    simp only [emb, ShiftHom.ofOneBlock_apply, Function.comp_apply] at hi
    exact Fin.castSucc_inj.mp hi
  have hemb_nsurj : ¬ Function.Surjective emb := by
    intro hsurj
    rcases hsurj ⟨fun _ => 2, hfixed⟩ with ⟨x, hx⟩
    have h0 := congrFun (congrArg Subtype.val hx) 0
    simp only [emb, ShiftHom.ofOneBlock_apply, Function.comp_apply] at h0
    have hlt : ((x.val 0).castSucc).val < 2 := (x.val 0).isLt
    rw [h0] at hlt
    exact (by decide : ¬ ((2 : Fin 3).val < 2)) hlt
  let fixedSub : Subshift (Fin 3) := markovShift fun a b : Fin 3 => a = 2 ∧ b = 2
  have hinv : ∀ {P : Fin 3 → Prop},
      (∀ a b, ((a.val < 2 ∧ b.val < 2) ∨ (a.val = 2 ∧ b.val = 2)) → (P a ↔ P b)) →
      ∀ y ∈ fullTwoShiftWithFixedPoint, P (y 0) → ∀ i : ℤ, P (y i) := by
    intro P hstep y hy h0 i
    rw [mem_fullTwoShiftWithFixedPoint] at hy
    induction i using Int.induction_on with
    | zero => exact h0
    | succ k ih => exact (hstep _ _ (hy (k : ℤ))).mp ih
    | pred k ih =>
      have h := hy (-(k : ℤ) - 1)
      have heq : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      rw [heq] at h
      exact (hstep _ _ h).mpr ih
  have hunion : fullTwoShiftWithFixedPoint = emb.image.union fixedSub := by
    ext y
    rw [Subshift.mem_union, emb.mem_image]
    constructor
    · intro hy
      by_cases h0 : (y 0).val < 2
      · have hall : ∀ i : ℤ, (y i).val < 2 :=
          hinv (P := fun a => a.val < 2)
            (fun a b h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) y hy h0
        exact Or.inl ⟨⟨fun i => ⟨(y i).val, hall i⟩, Subshift.mem_fullShift _⟩, by
          rw [ShiftHom.ofOneBlock_apply]
          exact funext fun _ => Fin.ext rfl⟩
      · have h02 : (y 0).val = 2 := by have := (y 0).isLt; omega
        have hall : ∀ i : ℤ, (y i).val = 2 :=
          hinv (P := fun a => a.val = 2)
            (fun a b h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) y hy h02
        exact Or.inr (mem_markovShift.mpr fun i => ⟨Fin.ext (hall i), Fin.ext (hall (i + 1))⟩)
    · rintro (⟨x, rfl⟩ | hy)
      · exact (emb x).property
      · have hy2 : y = fun _ => 2 := funext fun i => (mem_markovShift.mp hy i).left
        exact hy2 ▸ hfixed
  have hfullEnt : (Subshift.fullShift (Fin 2)).topEntropy = ((Real.log 2 : ℝ) : WithBot ℝ) := by
    rw [Subshift.topEntropy_fullShift]
    simp
  have himEnt : emb.image.topEntropy = ((Real.log 2 : ℝ) : WithBot ℝ) := by
    rcases emb.exists_equiv_image_of_injective hemb_inj with ⟨e⟩
    rw [← e.topEntropy_eq, hfullEnt]
  have hfixEnt : fixedSub.topEntropy = ((0 : ℝ) : WithBot ℝ) :=
    Subshift.topEntropy_of_finite
      ⟨fun _ => 2, mem_markovShift.mpr fun _ => ⟨rfl, rfl⟩⟩
      ((Set.finite_singleton (fun _ : ℤ => (2 : Fin 3))).subset fun y hy =>
        funext fun i => (mem_markovShift.mp hy i).left)
  have htargetEnt : fullTwoShiftWithFixedPoint.topEntropy = ((Real.log 2 : ℝ) : WithBot ℝ) := by
    rw [hunion, Subshift.topEntropy_union, himEnt, hfixEnt, ← WithBot.coe_max]
    congr 1
    exact max_eq_left (Real.log_nonneg (by norm_num))
  exact ⟨hSFT, hnotMix, ⟨emb, hemb_inj, hemb_nsurj⟩, hfullEnt.trans htargetEnt.symm, hfullEnt⟩

end BoundaryExample

end

end Cslib.SymbolicDynamics
