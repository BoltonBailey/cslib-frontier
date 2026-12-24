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

attribute [local grind =] shift_apply shiftBy_apply shiftBy_zero shiftBy_one shiftBy_shiftBy
  length_block getElem_block block_shiftBy block_take block_drop

section PeriodicOrbitInjection

variable {A V : Type*}

/-- Orbit equivalence relation on a set of two-sided sequences under integer shifts. -/
private def orbitSetoid {α : Type*} (U : Set (ℤ → α)) : Setoid U where
  r x y := ∃ k : ℤ, shiftBy k x.val = y.val
  iseqv :=
    ⟨fun _ => ⟨0, by grind⟩,
     fun ⟨k, hk⟩ => ⟨-k, by grind⟩,
     fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => ⟨k₂ + k₁, by grind⟩⟩

/-- Shifting a `q`-periodic sequence by `k` equals shifting by `(k % q).toNat`. -/
private theorem shiftBy_eq_shiftBy_emod {α : Type*} {x : ℤ → α} {q : ℕ}
    (hper : IsPeriodic x q) (k : ℤ) :
    shiftBy ((k % (q : ℤ)).toNat : ℤ) x = shiftBy k x := by
  have hpos : (0 : ℤ) < q := Int.natCast_pos.mpr hper.left
  have h0 : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k (ne_of_gt hpos)
  funext i
  have hstep : i + k = (i + ((k % (q : ℤ)).toNat : ℤ)) + (k / (q : ℤ)) * q := by
    have := Int.mul_ediv_add_emod k (q : ℤ)
    have := Int.toNat_of_nonneg h0
    linarith
  simp only [shiftBy_apply, hstep]
  exact (isPeriodic_add_mul hper _ _).symm

/-- Canonical orbit decomposition `Quotient (orbitSetoid U) × Fin q ≃ U` for a shift-invariant
set of sequences of exact least period `q ≥ 1`. -/
private theorem exists_orbit_decomp {α : Type*} {q : ℕ} (hq : 1 ≤ q) {U : Set (ℤ → α)}
    (hUsh : ∀ x k, shiftBy k x ∈ U ↔ x ∈ U) (hUper : ∀ x ∈ U, HasLeastPeriod x q) :
    ∃ (rep : Quotient (orbitSetoid U) → U) (e : Quotient (orbitSetoid U) × Fin q ≃ U),
      ∀ o (k : Fin q), (e (o, k)).val = shiftBy (k.val : ℤ) (rep o).val := by
  classical
  choose rep hrep using fun o : Quotient (orbitSetoid U) => Quotient.exists_rep o
  let toU : Quotient (orbitSetoid U) × Fin q → U :=
    fun p => ⟨shiftBy (p.snd.val : ℤ) (rep p.fst).val, (hUsh _ _).mpr (rep p.fst).property⟩
  refine ⟨rep, Equiv.ofBijective toU ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro ⟨o₁, k₁⟩ ⟨o₂, k₂⟩ heq
    have hval : shiftBy (k₁.val : ℤ) (rep o₁).val = shiftBy (k₂.val : ℤ) (rep o₂).val :=
      congrArg Subtype.val heq
    clear heq
    have ho : o₁ = o₂ := by
      rw [← hrep o₁, ← hrep o₂]
      exact Quotient.sound ⟨(k₁.val : ℤ) - k₂.val, by
        have := congrArg (shiftBy (-(k₂.val : ℤ))) hval
        grind⟩
    subst ho
    suffices hk : k₁ = k₂ by exact Prod.ext rfl hk
    by_contra hne
    have hne_val : k₁.val ≠ k₂.val := Fin.val_ne_of_ne hne
    clear hne
    wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
    · exact this k₂ k₁ hval.symm (Ne.symm hne_val) (by omega)
    have hper : IsPeriodic (rep o₁).val (k₂.val - k₁.val) :=
      isPeriodic_iff_shiftBy.mpr ⟨by omega, by
        have := congrArg (shiftBy (-(k₁.val : ℤ))) hval.symm
        grind⟩
    exact (hUper _ (rep o₁).property).right (k₂.val - k₁.val) (by omega) (by omega) hper
  · intro x
    let o := Quotient.mk (orbitSetoid U) x
    rcases Quotient.exact (hrep o) with ⟨k, hk⟩
    have hrlt : (k % (q : ℤ)).toNat < q := by
      have := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hq)
      omega
    exact ⟨(o, ⟨(k % (q : ℤ)).toNat, hrlt⟩),
      Subtype.ext ((shiftBy_eq_shiftBy_emod (hUper _ (rep o).property).left k).trans hk)⟩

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
  rcases exists_orbit_decomp hq hSsh hSper with ⟨repS, eS, heS⟩
  rcases exists_orbit_decomp hq hS'sh hS'per with ⟨repS', eS', heS'⟩
  have horb_le : Nat.card (Quotient (orbitSetoid S)) ≤ Nat.card (Quotient (orbitSetoid S')) := by
    rw [← Nat.card_congr eS, ← Nat.card_congr eS', Nat.card_prod, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Fin q), Fintype.card_fin] at hcard
    exact Nat.le_of_mul_le_mul_right hcard hq
  have _ : Fintype (Quotient (orbitSetoid S)) := Fintype.ofFinite _
  have _ : Fintype (Quotient (orbitSetoid S')) := Fintype.ofFinite _
  rcases Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using horb_le)
    with ⟨fOrb⟩
  let g : S → S' := fun x => eS' (fOrb (eS.symm x).fst, (eS.symm x).snd)
  refine ⟨g, fun x₁ x₂ h => ?_, fun x k => ?_⟩
  · have h1 := Prod.mk.inj (eS'.injective h)
    exact eS.symm.injective (Prod.ext (fOrb.injective h1.1) h1.2)
  · let o := (eS.symm x).fst
    let r := (eS.symm x).snd
    have hx_eq : x.val = shiftBy (r.val : ℤ) (repS o).val :=
      (congrArg Subtype.val (eS.apply_symm_apply x)).symm.trans (heS o r)
    let r' : Fin q := ⟨(((r.val : ℤ) + k) % (q : ℤ)).toNat, by
      have := Int.emod_lt_of_pos ((r.val : ℤ) + k) (Int.natCast_pos.mpr hq)
      omega⟩
    have hshift_eq : (⟨shiftBy k x.val, (hSsh x.val k).mpr x.property⟩ : S) = eS (o, r') := by
      apply Subtype.ext
      change shiftBy k x.val = (eS (o, r')).val
      rw [heS o r', shiftBy_eq_shiftBy_emod (hSper _ (repS o).property).left]
      grind
    rw [hshift_eq]
    change (eS' (fOrb (eS.symm (eS (o, r'))).fst, (eS.symm (eS (o, r'))).snd)).val =
      shiftBy k (eS' (fOrb o, r)).val
    rw [eS.symm_apply_apply, heS' (fOrb o) r', heS' (fOrb o) r,
      shiftBy_eq_shiftBy_emod (hS'per _ (repS' (fOrb o)).property).left]
    grind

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
    {y | y ∈ markovShift T ∧ HasLeastPeriod y q ∧
      (D.Q₀ ≤ q → y ∈ SafePeriodic T D.u D.hu.choose (D.D + 1 + D.a.length) q)}
  have hex_q : ∀ q : ℕ, 1 ≤ q → ∃ g : SX q → SY q, Function.Injective g ∧
      ∀ (x : SX q) (k : ℤ),
        (g ⟨shiftBy k x.val, (X.shiftBy_mem_iff k x.val).mpr x.property.left,
          (hasLeastPeriod_shiftBy_iff k x.val q).mpr x.property.right⟩).val =
          shiftBy k (g x).val := by
    intro q hq
    refine exists_shiftComm_inj_of_leastPeriod (S := SX q) (S' := SY q) hq
      (X.finite_hasLeastPeriod q)
      (((markovShift T).finite_hasLeastPeriod q).subset fun _ h => ⟨h.1, h.2.1⟩)
      (fun x k => and_congr (X.shiftBy_mem_iff k x) (hasLeastPeriod_shiftBy_iff k x q))
      (fun y k => and_congr ((markovShift T).shiftBy_mem_iff k y)
        (and_congr (hasLeastPeriod_shiftBy_iff k y q)
          (imp_congr_right fun _ => safePeriodic_shiftBy_iff T D.u D.hu.choose _ q k y)))
      (fun _ hx => hx.right) (fun _ hy => hy.2.1) ?_
    by_cases hQ : D.Q₀ ≤ q
    · have hSY : SY q = SafePeriodic T D.u D.hu.choose (D.D + 1 + D.a.length) q :=
        Set.ext fun _ => ⟨fun h => h.2.2 hQ, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun _ => ⟨h1, h2, h3⟩⟩⟩
      exact hSY ▸ (X.leastPeriodCount_eq_card q).symm ▸ D.hQ₀_safe q hQ
    · have hSY : SY q = {y | y ∈ markovShift T ∧ HasLeastPeriod y q} :=
        Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun h' => (hQ h').elim⟩⟩
      rw [hSY]
      change Nat.card {x // x ∈ X ∧ HasLeastPeriod x q} ≤
        Nat.card {y // y ∈ markovShift T ∧ HasLeastPeriod y q}
      rw [← X.leastPeriodCount_eq_card q, ← (markovShift T).leastPeriodCount_eq_card q]
      exact hPer q hq
  choose g hg_inj hg_sh using hex_q
  let φ₀ : (ℤ → A) → (ℤ → V) := fun x =>
    if hx : x ∈ perSet X n then
      (g hx.2.choose hx.2.choose_spec.1 ⟨x, hx.1, hx.2.choose_spec.2.2⟩).val
    else fun _ => D.v₀
  have hφ₀_at : ∀ {x : ℤ → A} (hx : x ∈ perSet X n) {q : ℕ} (hq1 : 1 ≤ q)
      (hlp : HasLeastPeriod x q), φ₀ x = (g q hq1 ⟨x, hx.left, hlp⟩).val := by
    intro x hx q hq1 hlp
    simp only [φ₀, hx, ↓reduceDIte]
    have hqeq : hx.right.choose = q := hasLeastPeriod_unique hx.right.choose_spec.right.right hlp
    subst hqeq
    rfl
  have hφ₀_memSY : ∀ {x : ℤ → A} (hx : x ∈ perSet X n) {q : ℕ} (hlp : HasLeastPeriod x q),
      φ₀ x ∈ SY q := by
    intro x hx q hlp
    rcases hx.right with ⟨q', hq'1, _, hlp'⟩
    cases hasLeastPeriod_unique hlp' hlp
    exact (hφ₀_at hx hq'1 hlp).symm ▸ (g q hq'1 ⟨x, hx.left, hlp⟩).property
  refine ⟨φ₀, fun x hx => (hφ₀_memSY hx hx.2.choose_spec.2.2).1, fun x hx k => ?_,
    fun x₁ hx₁ x₂ hx₂ heq => ?_, fun x hx q hlp => (hφ₀_memSY hx hlp).2.1,
    fun x hx q hlp hQ => (hφ₀_memSY hx hlp).2.2 hQ⟩
  · rcases hx.right with ⟨q, hq1, _, hlp⟩
    rw [hφ₀_at (mem_perSet_shiftBy hx k) hq1 ((hasLeastPeriod_shiftBy_iff k x q).mpr hlp),
      hφ₀_at hx hq1 hlp]
    exact hg_sh q hq1 ⟨x, hx.left, hlp⟩ k
  · rcases hx₁.right with ⟨q₁, hq₁1, _, hlp₁⟩
    rcases hx₂.right with ⟨q₂, hq₂1, _, hlp₂⟩
    cases hasLeastPeriod_unique (hφ₀_memSY hx₁ hlp₁).2.1 (heq ▸ (hφ₀_memSY hx₂ hlp₂).2.1)
    rw [hφ₀_at hx₁ hq₁1 hlp₁, hφ₀_at hx₂ hq₁1 hlp₂] at heq
    exact congrArg Subtype.val (hg_inj q₁ hq₁1 (Subtype.ext heq))

private theorem occursIn_periodicSeq_of_block_eq_uR [Finite A] {X : Subshift A} {T : V → V → Prop}
    (D : MarkerCodeData X T) {y : ℤ → V} {su : ℤ} {M : ℕ}
    (hM : M ≤ D.R * D.u.length)
    (huR : block y su (D.R * D.u.length) = (List.replicate D.R D.u).flatten) :
    OccursIn (block y su M) (periodicSeq D.u D.hu.choose) := by
  have h1 := congrArg (List.take M) huR
  rw [block_take, Nat.min_eq_left hM] at h1
  rw [h1]
  exact occursIn_of_infix (List.take_prefix _ _).isInfix ⟨0, by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    exact block_periodicSeq_flatten_replicate D.u D.hu.choose D.R⟩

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
      have h2 := congrArg (List.take (q + D.u.length))
        (block_periodicSeq_flatten_replicate D.u D.hu.choose D.R)
      grind
    have hper_sh : IsPeriodic (shiftBy (-su) (periodicSeq D.u D.hu.choose)) D.u.length :=
      (isPeriodic_shiftBy_iff _ _ _).mpr (isPeriodic_periodicSeq D.u D.hu.choose)
    have heq := isPeriodic_eq_of_block_eq_add hlp.left hper_sh su hblk
    exact D.ha_not_u ((occursIn_shiftBy_iff _ _ _).mp ⟨sa, heq ▸ ha⟩)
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

local grind_pattern perRadius_ge => perRadius n

/-- Sequences `p` and `x` agree on the symmetric window `[-K, K]` of radius `perRadius n`. -/
private abbrev agreeK (n : ℕ) (p x : ℤ → A) : Prop :=
  block x (-(perRadius n : ℤ)) (2 * perRadius n + 1) =
    block p (-(perRadius n : ℤ)) (2 * perRadius n + 1)

private theorem agreeK_apply {n : ℕ} {p x : ℤ → A} (h : agreeK n p x) {d : ℤ}
    (hd1 : -(perRadius n : ℤ) ≤ d) (hd2 : d ≤ perRadius n) : x d = p d := by
  have h1 := (block_eq_iff x p (-(perRadius n : ℤ)) (-(perRadius n : ℤ))
    (2 * perRadius n + 1)).mp h (d + perRadius n).toNat (by omega)
  rwa [show -(perRadius n : ℤ) + ((d + perRadius n).toNat : ℤ) = d by omega] at h1

/-- `x` lies in the `perRadius n`-neighborhood of some periodic point in `perSet X n`. -/
private abbrev inPerNbhd (X : Subshift A) (n : ℕ) (x : ℤ → A) : Prop :=
  ∃ p ∈ perSet X n, agreeK n p x

/-- Bridge transition helper: consecutive entries inside `D.bridge u v` satisfy `T`. -/
private theorem bridge_step [Finite A] {X : Subshift A} {T : V → V → Prop} (D : MarkerCodeData X T)
    (u v : V) {k : ℕ} (hk : k + 1 < D.N) :
    T ((D.bridge u v)[k]'(by rw [D.hblen]; omega))
      ((D.bridge u v)[k + 1]'(by rw [D.hblen]; omega)) :=
  isWalk_of_infix ⟨[u], [v], rfl⟩ (D.hbwalk u v) k (by rw [D.hblen]; exact hk)

/-- Bridge transition helper: `u` transitions to the first entry of `D.bridge u v`. -/
private theorem bridge_first [Finite A] {X : Subshift A} {T : V → V → Prop} (D : MarkerCodeData X T)
    (u v : V) :
    T u ((D.bridge u v)[0]'(by rw [D.hblen]; have := D.hN1; omega)) := by
  simpa using (isWalk_append_iff.mp (isWalk_append_iff.mp (D.hbwalk u v)).left).right.right
    (by simp) (by rw [D.hblen]; have := D.hN1; omega)

/-- Bridge transition helper: the last entry of `D.bridge u v` transitions to `v`. -/
private theorem bridge_last [Finite A] {X : Subshift A} {T : V → V → Prop} (D : MarkerCodeData X T)
    (u v : V) :
    T ((D.bridge u v)[D.N - 1]'(by rw [D.hblen]; have := D.hN1; omega)) v := by
  have hN1 := D.hN1
  have hstep := (isWalk_append_iff.mp (D.hbwalk u v)).right.right (by simp) (by simp)
  rw [List.getElem_append_right (by simp [D.hblen]; omega)] at hstep
  simpa [D.hblen] using hstep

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
  have hXη₂ : hX < D.η₂ := WithBot.coe_lt_coe.mp (hhX ▸ D.hη₂_gt)
  let lam₁ : ℝ := (hX + D.η₂) / 2
  let pad : ℕ := D.m.length + 2 * D.N
  have hevX := Subshift.eventually_blockCount_le_exp (X := X) (r := lam₁)
    (by rw [hhX, WithBot.coe_lt_coe]; dsimp only [lam₁]; linarith)
  have hlim : Filter.Tendsto (fun L : ℕ => (D.η₂ - lam₁) * L) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by dsimp only [lam₁]; linarith) tendsto_natCast_atTop_atTop
  have hallL : ∀ᶠ L : ℕ in Filter.atTop,
      pad + D.D * D.D + 2 ≤ L ∧
      (X.blockCount L : ℝ) ≤ Real.exp (D.η₂ * ((L - pad : ℕ) : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (pad + D.D * D.D + 2), hevX,
      hlim.eventually_ge_atTop (D.η₂ * pad)] with L h1 h2 h3
    refine ⟨h1, h2.trans (Real.exp_le_exp.mpr ?_)⟩
    rw [Nat.cast_sub (by omega : pad ≤ L)]
    linarith
  rcases Filter.eventually_atTop.mp hallL with ⟨n, hn_all⟩
  have hn_base : pad + D.D * D.D + 2 ≤ n := (hn_all n le_rfl).left
  have hex_enc : ∀ L : ℕ,
      ∃ enc : List A → List V, n ≤ L →
        (∀ w ∈ X.blocks L, enc w ∈ D.codewords (L - pad)) ∧ Set.InjOn enc (X.blocks L) := by
    intro L
    by_cases hL : n ≤ L
    · rcases hn_all L hL with ⟨hLpad, h1⟩
      have _ : Fintype (X.blocks L) := (X.blocks_finite L).fintype
      have hle : Fintype.card (X.blocks L) ≤ Fintype.card (D.codewords (L - pad)) := by
        rw [← Nat.card_eq_fintype_card, ← Subshift.blockCount_eq_card, Fintype.card_coe]
        exact_mod_cast h1.trans (D.hcode_card (by omega : D.D * D.D ≤ L - pad))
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
  have hInPer_win : HasWindowRadius (perRadius n) (inPerNbhd X n) := fun _ _ hblk => by
    simp only [inPerNbhd, agreeK, hblk]
  have hC_aper : ∀ x ∈ X, ¬ inPerNbhd X n x → ∀ q : ℕ, 0 < q → q < n → ¬ IsPeriodic x q :=
    fun x hx hxC q hq0 hqn hper => by
      rcases exists_hasLeastPeriod_of_isPeriodic hper with ⟨d, hdvd, hdlp⟩
      exact hxC ⟨x, ⟨hx, d, hdlp.1.1, lt_of_le_of_lt (Nat.le_of_dvd hq0 hdvd) hqn, hdlp⟩, rfl⟩
  rcases exists_markerSet (by omega : 1 ≤ n) hInPer_win.not hC_aper with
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
  cases hp : C.prevMarker y <;> cases hn : C.nextMarker y <;>
    first | rfl | simp [hnotShort _ _ hp hn]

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
    simp [longOut, leftBoundaryOut, rightBoundaryOut, show ¬ -a < D.m.length by omega, ha, hb]

private theorem longOut_interior (C : KriegerCoder D) (y : ℤ → A) {pm nm : Option ℤ}
    (hpm : ∀ a, pm = some a → ¬ -a < D.m.length + D.N)
    (hnm : ∀ b, nm = some b → ¬ (1 ≤ b ∧ b ≤ D.N)) :
    C.longOut y pm nm = C.φ₀ (C.perAt y (C.interiorOffset pm nm)) 0 := by
  have hL : C.leftBoundaryOut y pm = none := by
    cases pm with
    | none => rfl
    | some a =>
      have ha := hpm a rfl
      simp [leftBoundaryOut, show ¬ -a < D.m.length by omega, ha]
  have hR : C.rightBoundaryOut y nm = none := by
    cases nm with
    | none => rfl
    | some b => simp [rightBoundaryOut, hnm b rfl]
  simp [longOut, hL, hR]

private theorem interiorOffset_natAbs_le (C : KriegerCoder D) {pm nm : Option ℤ}
    (hpm : ∀ a, pm = some a → -(3 * C.n : ℤ) ≤ a ∧ a ≤ 0)
    (hnm : ∀ b, nm = some b → 1 ≤ b ∧ b ≤ 3 * C.n) :
    (C.interiorOffset pm nm).natAbs ≤ C.n := by
  have h2 : ((nm.bind fun b => if b ≤ C.n then some (b - C.n) else none).getD 0).natAbs ≤ C.n := by
    cases h : nm with
    | none => simp
    | some b =>
      have := hnm b h
      simp only [Option.bind_some]
      split_ifs <;> simp only [Option.getD_some, Option.getD_none] <;> omega
  cases h : pm with
  | none => simpa only [interiorOffset, h, Option.bind_none, Option.getD_none] using h2
  | some a =>
    have := hpm a h
    simp only [interiorOffset, Option.bind_some]
    split_ifs <;> simp only [Option.getD_some, Option.getD_none] <;> first | exact h2 | omega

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
  exact isPeriodic_eq_of_block_eq_add hlp₁.left hlp₂.left i (by grind)

private theorem agreeK_unique (C : KriegerCoder D) {p₁ p₂ x : ℤ → A}
    (hp₁ : p₁ ∈ perSet X C.n) (hp₂ : p₂ ∈ perSet X C.n)
    (h₁ : agreeK C.n p₁ x) (h₂ : agreeK C.n p₂ x) : p₁ = p₂ := by
  refine C.perSet_eq_of_block_eq hp₁ hp₂ (-(perRadius C.n : ℤ)) ?_
  have ht := congrArg (List.take (2 * C.n)) (h₁.symm.trans h₂)
  grind

private theorem agreeK_step (C : KriegerCoder D) {p₁ p₂ x : ℤ → A}
    (hp₁ : p₁ ∈ perSet X C.n) (hp₂ : p₂ ∈ perSet X C.n)
    (h₁ : agreeK C.n p₁ x) (h₂ : agreeK C.n p₂ (shift x)) : p₂ = shift p₁ := by
  have hsp₁ : shift p₁ ∈ perSet X C.n := by simpa [shiftBy_one] using mem_perSet_shiftBy hp₁ 1
  refine C.perSet_eq_of_block_eq hp₂ hsp₁ (-(perRadius C.n : ℤ)) ((block_eq_iff _ _ _ _ _).mpr ?_)
  intro k hk
  have heq2 := (block_eq_iff _ _ _ _ _).mp h₂ k (by grind)
  have heq1 := (block_eq_iff _ _ _ _ _).mp h₁ (k + 1) (by grind)
  grind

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
    | zero => intro _; simpa [p, shiftBy_shiftBy] using hUK₀
    | succ d ih =>
      intro hd
      rcases hIn (lo + (d + 1 : ℕ)) (by omega) hd with ⟨p', hp', hUK'⟩
      have hsh_x : shift (shiftBy (lo + d) x) = shiftBy (lo + (d + 1 : ℕ)) x := by grind
      have hsh_p : shift (shiftBy (lo + d) p) = shiftBy (lo + (d + 1 : ℕ)) p := by grind
      have heq := C.agreeK_step (mem_perSet_shiftBy hp (lo + d)) hp' (ih (by omega)) (hsh_x ▸ hUK')
      rwa [heq, hsh_p] at hUK'
  intro t ht1 ht2
  have h := hnat (t - lo).toNat (by omega)
  rwa [show lo + ((t - lo).toNat : ℤ) = t by omega] at h

/-- If `shiftBy t x` lies in `inPerNbhd X C.n` on a nonempty convex subset `I ⊆ ℤ`, then a single
periodic point `p ∈ perSet X C.n` witnesses `agreeK` across all of `I`. -/
private theorem agreeK_convex (C : KriegerCoder D) {x : ℤ → A} {I : ℤ → Prop} {t₀ : ℤ}
    (ht₀ : I t₀) (hconv : ∀ a b t, I a → I b → a ≤ t → t ≤ b → I t)
    (hIn : ∀ t, I t → inPerNbhd X C.n (shiftBy t x)) :
    ∃ p ∈ perSet X C.n, ∀ t, I t → agreeK C.n (shiftBy t p) (shiftBy t x) := by
  rcases hIn t₀ ht₀ with ⟨p₀, hp₀, hUK₀⟩
  let p : ℤ → A := shiftBy (-t₀) p₀
  have hp : p ∈ perSet X C.n := mem_perSet_shiftBy hp₀ (-t₀)
  refine ⟨p, hp, fun t ht => ?_⟩
  rcases C.agreeK_interval (min_le_max (a := t) (b := t₀)) (fun r hr1 hr2 => hIn r (by
      rcases le_total t t₀ with h | h
      · exact hconv t t₀ r ht ht₀ (by omega) (by omega)
      · exact hconv t₀ t r ht₀ ht (by omega) (by omega))) with ⟨p', hp', hUK'⟩
  have h2 : agreeK C.n (shiftBy t₀ p) (shiftBy t₀ x) := by simpa [p, shiftBy_shiftBy] using hUK₀
  have heq : p' = p := by
    have := congrArg (shiftBy (-t₀)) (C.agreeK_unique (mem_perSet_shiftBy hp' _)
      (mem_perSet_shiftBy hp _) (hUK' t₀ (min_le_right _ _) (le_max_right _ _)) h2)
    grind
  exact heq ▸ hUK' t (min_le_left _ _) (le_max_left _ _)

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
  have := C.agreeK_unique hex.choose_spec.left hdp hex.choose_spec.right hUK
  grind

private theorem perAt_shiftBy_eq (C : KriegerCoder D) {x p : ℤ → A} {s t : ℤ}
    (hp : p ∈ perSet X C.n) (hUK : agreeK C.n (shiftBy t p) (shiftBy t x)) :
    C.perAt (shiftBy s x) (t - s) = shiftBy s p :=
  C.perAt_eq (mem_perSet_shiftBy hp s) (by
    rw [shiftBy_shiftBy, shiftBy_shiftBy, sub_add_cancel]
    exact hUK)

private theorem prevMarker_eq_some (C : KriegerCoder D) {x : ℤ → A} {s i : ℤ}
    (hdist : s - 3 * C.n ≤ i) (hi : i ≤ s) (hFi : C.F (shiftBy i x))
    (hno : ∀ t : ℤ, i < t → t ≤ s → ¬ C.F (shiftBy t x)) :
    C.prevMarker (shiftBy s x) = some (i - s) := by
  classical
  have hmem : (s - i).toNat ≤ 3 * C.n ∧ C.F (shiftBy (-((s - i).toNat : ℤ)) (shiftBy s x)) :=
    ⟨by omega, by rwa [shiftBy_shiftBy, show -((s - i).toNat : ℤ) + s = i by omega]⟩
  have hex : ∃ d : ℕ, d ≤ 3 * C.n ∧ C.F (shiftBy (-(d : ℤ)) (shiftBy s x)) := ⟨_, hmem⟩
  simp only [prevMarker, hex, ↓reduceDIte]
  have hfind : Nat.find hex = (s - i).toNat := by
    refine le_antisymm (Nat.find_min' hex hmem) ?_
    by_contra hlt
    have hspec := Nat.find_spec hex
    rw [shiftBy_shiftBy] at hspec
    exact hno (-(Nat.find hex : ℤ) + s) (by omega) (by omega) hspec.right
  grind

private theorem prevMarker_eq_none (C : KriegerCoder D) {x : ℤ → A} {s : ℤ}
    (hno : ∀ t : ℤ, s - 3 * C.n ≤ t → t ≤ s → ¬ C.F (shiftBy t x)) :
    C.prevMarker (shiftBy s x) = none := by
  classical
  simp only [prevMarker, dite_eq_right_iff]
  rintro ⟨d, hd, hFd⟩
  rw [shiftBy_shiftBy] at hFd
  exact (hno (-(d : ℤ) + s) (by omega) (by omega) hFd).elim

private theorem nextMarker_eq_some (C : KriegerCoder D) {x : ℤ → A} {s j : ℤ}
    (hj : s < j) (hdist : j ≤ s + 3 * C.n) (hFj : C.F (shiftBy j x))
    (hno : ∀ t : ℤ, s < t → t < j → ¬ C.F (shiftBy t x)) :
    C.nextMarker (shiftBy s x) = some (j - s) := by
  classical
  have hmem : 1 ≤ (j - s).toNat ∧ (j - s).toNat ≤ 3 * C.n ∧
      C.F (shiftBy ((j - s).toNat : ℤ) (shiftBy s x)) :=
    ⟨by omega, by omega, by rwa [shiftBy_shiftBy, show ((j - s).toNat : ℤ) + s = j by omega]⟩
  have hex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 3 * C.n ∧ C.F (shiftBy (d : ℤ) (shiftBy s x)) := ⟨_, hmem⟩
  simp only [nextMarker, hex, ↓reduceDIte]
  have hfind : Nat.find hex = (j - s).toNat := by
    refine le_antisymm (Nat.find_min' hex hmem) ?_
    by_contra hlt
    have hspec := Nat.find_spec hex
    rw [shiftBy_shiftBy] at hspec
    exact hno ((Nat.find hex : ℤ) + s) (by omega) (by omega) hspec.right.right
  grind

private theorem nextMarker_eq_none (C : KriegerCoder D) {x : ℤ → A} {s : ℤ}
    (hno : ∀ t : ℤ, s < t → t ≤ s + 3 * C.n → ¬ C.F (shiftBy t x)) :
    C.nextMarker (shiftBy s x) = none := by
  classical
  simp only [nextMarker, dite_eq_right_iff]
  rintro ⟨d, hd1, hd2, hFd⟩
  rw [shiftBy_shiftBy] at hFd
  exact (hno ((d : ℤ) + s) (by omega) (by omega) hFd).elim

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
  rcases D.hcode_mem (by omega) (C.encode L w) (C.henc_mem L hL w hw) with ⟨hclen, hcl, hc0, _⟩
  have hcpos : 0 < (C.encode L w).length := hcl.choose
  have hsw_eq : C.shortWord L w =
      D.m ++ D.bridge (D.m[D.m.length - 1]'(by omega)) D.v₀ ++ C.encode L w ++
      D.bridge ((C.encode L w)[(C.encode L w).length - 1]'(by omega)) (D.m[0]'hLm_pos) := by
    simp only [shortWord, hcpos, ↓reduceDIte]
  let pre := D.m ++ D.bridge (D.m[D.m.length - 1]'(by omega)) D.v₀ ++ C.encode L w
  have hm_b1_c : IsWalk T pre :=
    isWalk_append_bridge_append D.hm_closed.choose_spec.left hcl.choose_spec.left hLm_pos hcpos
      (by rw [hc0]; exact D.hbwalk _ _)
  have hplen : pre.length =
      (D.m ++ D.bridge (D.m[D.m.length - 1]'(by omega)) D.v₀).length + (C.encode L w).length :=
    List.length_append
  have hpre_pos : 0 < pre.length := by omega
  have hpre_0 : pre[0]'hpre_pos = D.m[0]'hLm_pos := by
    simp only [pre, List.append_assoc, List.getElem_append_left hLm_pos]
  have hpre_last : pre[pre.length - 1]'(by omega) =
      (C.encode L w)[(C.encode L w).length - 1]'(by omega) := by
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega
  have hclosed : IsClosedWalk T (C.shortWord L w) := by
    rw [hsw_eq]
    refine isClosedWalk_append_bridge_closed hm_b1_c hpre_pos ?_
    rw [hpre_last, hpre_0]
    exact D.hbwalk _ _
  have hsw_0 : (C.shortWord L w)[0]'hclosed.choose = D.m[0]'hLm_pos := by
    simp only [hsw_eq]
    rw [List.getElem_append_left hpre_pos, hpre_0]
  refine ⟨?_, hclosed.choose_spec.left, ?_, ?_, hclosed.choose, hsw_0 ▸ hclosed.choose_spec.right⟩
  · simp only [hsw_eq, List.length_append, D.hblen, hclen]
    omega
  · simp only [hsw_eq, List.append_assoc, List.take_left]
  · rw [hsw_eq, List.append_assoc (D.m ++ _),
      List.drop_left' (by simp [D.hblen]), ← hclen, List.take_left]

/-- `C.localOut` depends only on the finite block of radius `C.windowRadius` around `0`. -/
private theorem localOut_window (C : KriegerCoder D) {y₁ y₂ : ℤ → A}
    (hblk : block y₁ (-(C.windowRadius : ℤ)) (2 * C.windowRadius + 1) =
      block y₂ (-(C.windowRadius : ℤ)) (2 * C.windowRadius + 1)) :
    C.localOut y₁ = C.localOut y₂ := by
  classical
  have hn_base := C.hn_base
  have hcoord : ∀ t : ℤ, t.natAbs ≤ C.windowRadius → y₁ t = y₂ t := fun t ht => by
    have h1 := (block_eq_iff _ _ _ _ _).mp hblk (t + C.windowRadius).toNat (by omega)
    rwa [show -(C.windowRadius : ℤ) + ((t + C.windowRadius).toNat : ℤ) = t by omega] at h1
  have hfind_congr : ∀ {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
      [Decidable (∃ d, P d)] [Decidable (∃ d, Q d)] (f : ℕ → ℤ), (∀ d, P d ↔ Q d) →
      (if h : ∃ d, P d then some (f (Nat.find h)) else none) =
      (if h : ∃ d, Q d then some (f (Nat.find h)) else none) := by
    intro P Q _ _ _ _ f hiff
    have hPQ : P = Q := funext fun d => propext (hiff d)
    subst hPQ
    congr!
  have hWRF : C.R_F + 3 * C.n ≤ C.windowRadius := le_max_left _ _
  have hWRK : perRadius C.n + C.n ≤ C.windowRadius := le_max_right _ _
  have hF_iff : ∀ k : ℤ, k.natAbs ≤ 3 * C.n → (C.F (shiftBy k y₁) ↔ C.F (shiftBy k y₂)) :=
    fun k hk => (C.hF_win.shiftBy k).mono (by omega) y₁ y₂
      ((block_eq_iff y₁ y₂ (-((C.R_F + 3 * C.n : ℕ) : ℤ)) _ (2 * (C.R_F + 3 * C.n) + 1)).mpr
        fun j hj => hcoord _ (by omega))
  have hpm : C.prevMarker y₁ = C.prevMarker y₂ :=
    hfind_congr (fun d => -(d : ℤ)) fun d => and_congr_right fun hd => hF_iff (-(d : ℤ)) (by omega)
  have hnm : C.nextMarker y₁ = C.nextMarker y₂ :=
    hfind_congr (fun d => (d : ℤ)) fun d =>
      and_congr_right fun _ => and_congr_right fun hd => hF_iff (d : ℤ) (by omega)
  have hpa : ∀ d : ℤ, d.natAbs ≤ C.n → C.perAt y₁ d = C.perAt y₂ d := fun d hd => by
    have hblk_d : block (shiftBy d y₁) (-(perRadius C.n : ℤ)) (2 * perRadius C.n + 1) =
        block (shiftBy d y₂) (-(perRadius C.n : ℤ)) (2 * perRadius C.n + 1) :=
      (block_eq_iff _ _ _ _ _).mpr fun k hk => hcoord (-(perRadius C.n : ℤ) + k + d) (by omega)
    by_cases h1 : ∃ p ∈ perSet X C.n, agreeK C.n p (shiftBy d y₁)
    · have hdp := mem_perSet_shiftBy h1.choose_spec.left (-d)
      have hUK1 : agreeK C.n (shiftBy d (shiftBy (-d) h1.choose)) (shiftBy d y₁) := by
        simpa [shiftBy_shiftBy] using h1.choose_spec.right
      exact (C.perAt_eq hdp hUK1).trans
        (C.perAt_eq hdp (by simpa only [agreeK, hblk_d] using hUK1)).symm
    · have h2 : ¬ ∃ p ∈ perSet X C.n, agreeK C.n p (shiftBy d y₂) := by
        simpa only [agreeK, hblk_d] using h1
      simp only [perAt, h1, h2, ↓reduceDIte, hcoord 0 (by simp)]
  have hprev_bd : ∀ a : ℤ, C.prevMarker y₁ = some a → -(3 * C.n : ℤ) ≤ a ∧ a ≤ 0 := fun a ha => by
    simp only [prevMarker] at ha
    split_ifs at ha with h
    have := Nat.find_spec h
    grind
  have hnext_bd : ∀ b : ℤ, C.nextMarker y₁ = some b → 1 ≤ b ∧ b ≤ 3 * C.n := fun b hb => by
    simp only [nextMarker] at hb
    split_ifs at hb with h
    have := Nat.find_spec h
    grind
  have hlong : C.longOut y₁ (C.prevMarker y₁) (C.nextMarker y₁) =
      C.longOut y₂ (C.prevMarker y₁) (C.nextMarker y₁) := by
    have hL : C.leftBoundaryOut y₁ (C.prevMarker y₁) =
        C.leftBoundaryOut y₂ (C.prevMarker y₁) := by
      cases hp : C.prevMarker y₁ with
      | none => rfl
      | some a =>
        have := hprev_bd a hp
        simp only [leftBoundaryOut]
        split_ifs <;> first | rfl | simp only [hpa (a + C.n) (by omega)]
    have hR : C.rightBoundaryOut y₁ (C.nextMarker y₁) =
        C.rightBoundaryOut y₂ (C.nextMarker y₁) := by
      cases hn : C.nextMarker y₁ with
      | none => rfl
      | some b =>
        have := hnext_bd b hn
        simp only [rightBoundaryOut]
        split_ifs <;> first | rfl | simp only [hpa (b - C.n) (by omega)]
    simp only [longOut, hL, hR, hpa _ (C.interiorOffset_natAbs_le hprev_bd hnext_bd)]
  dsimp only [localOut]
  rw [← hpm, ← hnm]
  cases hpa1 : C.prevMarker y₁ with
  | none => simpa [hpa1] using hlong
  | some a =>
    cases hna1 : C.nextMarker y₁ with
    | none => simpa [hpa1, hna1] using hlong
    | some b =>
      have := hprev_bd a hpa1
      have := hnext_bd b hna1
      by_cases h0 : b - a < 3 * C.n
      · simp only [h0, ↓reduceIte,
          (block_eq_iff y₁ y₂ a a (b - a).toNat).mpr fun k hk => hcoord (a + k) (by omega)]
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
  have hsep := C.hF_sep x hx i j hij hFi hFj
  have hLge : C.n ≤ L := by omega
  have hsw := C.shortWord_spec hLge ⟨X.block_mem_language hx i L, length_block _ _ _⟩
  refine ⟨hLge, hsw.left, fun s his hsj => ?_⟩
  have hpm := C.prevMarker_eq_some (x := x) (s := s) (i := i) (by omega) his hFi
    (fun t ht1 ht2 => hno t ht1 (by omega))
  have hnm := C.nextMarker_eq_some (x := x) (s := s) (j := j) hsj (by omega) hFj
    (fun t ht1 ht2 => hno t (by omega) ht2)
  have hblk : block (shiftBy s x) (i - s) L = block x i L := by grind
  simp only [codeFun, localOut, hpm, hnm, show (j - s) - (i - s) < 3 * C.n by omega, ↓reduceIte,
    show ((j - s) - (i - s)).toNat = L by omega, hblk,
    show (-(i - s)).toNat = (s - i).toNat by omega,
    show (s - i).toNat < (C.shortWord L (block x i L)).length from hsw.left.symm ▸ (by omega),
    ↓reduceDIte]
  rfl

/-- A maximal marker-free interval `(lo, hi)` of `x` (`lo, hi : Option ℤ`, length `≥ 3n` when
bounded on both sides), unifying markerless orbits, long gaps, and half-infinite gaps. -/
private structure NonShortGap (C : KriegerCoder D) (x : ℤ → A) where
  lo : Option ℤ
  hi : Option ℤ
  hlo : ∀ i, lo = some i → C.F (shiftBy i x)
  hhi : ∀ j, hi = some j → C.F (shiftBy j x)
  hgap : ∀ i j, lo = some i → hi = some j → 3 * C.n ≤ j - i
  hno : ∀ t, (∀ i, lo = some i → i < t) → (∀ j, hi = some j → t < j) → ¬ C.F (shiftBy t x)

private abbrev NonShortGap.InSpan {C : KriegerCoder D} {x : ℤ → A}
    (G : NonShortGap C x) (s : ℤ) : Prop :=
  (∀ i, G.lo = some i → i ≤ s) ∧ (∀ j, G.hi = some j → s < j)

private abbrev NonShortGap.InCore {C : KriegerCoder D} {x : ℤ → A}
    (G : NonShortGap C x) (t : ℤ) : Prop :=
  (∀ i, G.lo = some i → i + C.n ≤ t) ∧ (∀ j, G.hi = some j → t ≤ j - C.n)

private abbrev NonShortGap.InInterior {C : KriegerCoder D} {x : ℤ → A}
    (G : NonShortGap C x) (s : ℤ) : Prop :=
  (∀ i, G.lo = some i → i + D.m.length + D.N ≤ s) ∧ (∀ j, G.hi = some j → s < j - D.N)

/-- Transport a `NonShortGap` across two sequences with identical marker positions. -/
private def NonShortGap.of_iff {C : KriegerCoder D} {x y : ℤ → A} (G : NonShortGap C x)
    (hF : ∀ t, C.F (shiftBy t x) ↔ C.F (shiftBy t y)) : NonShortGap C y where
  lo := G.lo
  hi := G.hi
  hlo i h := (hF i).mp (G.hlo i h)
  hhi j h := (hF j).mp (G.hhi j h)
  hgap := G.hgap
  hno t h1 h2 := mt (hF t).mpr (G.hno t h1 h2)

private theorem NonShortGap.inCore_left {C : KriegerCoder D} {x : ℤ → A} (G : NonShortGap C x)
    {i : ℤ} (hlo : G.lo = some i) : G.InCore (i + C.n) := by
  refine ⟨by simp [hlo], fun j hj => ?_⟩
  have := G.hgap i j hlo hj
  omega

private theorem NonShortGap.inCore_right {C : KriegerCoder D} {x : ℤ → A} (G : NonShortGap C x)
    {j : ℤ} (hhi : G.hi = some j) : G.InCore (j - C.n) := by
  refine ⟨fun i hi => ?_, by simp [hhi]⟩
  have := G.hgap i j hi hhi
  omega

private theorem NonShortGap.prevMarker_eq {C : KriegerCoder D} {x : ℤ → A} (G : NonShortGap C x)
    {s : ℤ} (hs : G.InSpan s) :
    C.prevMarker (shiftBy s x) =
      G.lo.bind fun i => if s - 3 * C.n ≤ i then some (i - s) else none := by
  cases hlo : G.lo with
  | none =>
    exact C.prevMarker_eq_none fun t _ ht2 =>
      G.hno t (by simp [hlo]) fun j hj => lt_of_le_of_lt ht2 (hs.2 j hj)
  | some i =>
    simp only [Option.bind_some]
    split_ifs with h
    · exact C.prevMarker_eq_some h (hs.1 i hlo) (G.hlo i hlo) fun t ht1 ht2 =>
        G.hno t (by simpa [hlo] using ht1) fun j hj => lt_of_le_of_lt ht2 (hs.2 j hj)
    · exact C.prevMarker_eq_none fun t ht1 ht2 =>
        G.hno t (fun _ h' => by grind) fun j hj => lt_of_le_of_lt ht2 (hs.2 j hj)

private theorem NonShortGap.nextMarker_eq {C : KriegerCoder D} {x : ℤ → A} (G : NonShortGap C x)
    {s : ℤ} (hs : G.InSpan s) :
    C.nextMarker (shiftBy s x) =
      G.hi.bind fun j => if j ≤ s + 3 * C.n then some (j - s) else none := by
  cases hhi : G.hi with
  | none =>
    exact C.nextMarker_eq_none fun t ht1 _ =>
      G.hno t (fun i hi' => lt_of_le_of_lt (hs.1 i hi') ht1) (by simp [hhi])
  | some j =>
    simp only [Option.bind_some]
    split_ifs with h
    · exact C.nextMarker_eq_some (hs.2 j hhi) h (G.hhi j hhi) fun t ht1 ht2 =>
        G.hno t (fun i hi' => lt_of_le_of_lt (hs.1 i hi') ht1) (by simpa [hhi] using ht2)
    · exact C.nextMarker_eq_none fun t ht1 ht2 =>
        G.hno t (fun i hi' => lt_of_le_of_lt (hs.1 i hi') ht1) fun _ h' => by grind

private theorem NonShortGap.codeFun_eq_longOut {C : KriegerCoder D} {x : ℤ → A}
    (G : NonShortGap C x) {s : ℤ} (hs : G.InSpan s) :
    C.codeFun x s = C.longOut (shiftBy s x)
      (C.prevMarker (shiftBy s x)) (C.nextMarker (shiftBy s x)) := by
  refine C.localOut_eq_longOut fun a b ha hb => ?_
  rw [G.prevMarker_eq hs] at ha
  rw [G.nextMarker_eq hs] at hb
  cases hlo : G.lo with
  | none => simp [hlo] at ha
  | some i =>
    cases hhi : G.hi with
    | none => simp [hhi] at hb
    | some j =>
      have := G.hgap i j hlo hhi
      simp only [hlo, hhi, Option.bind_some] at ha hb
      grind

private theorem NonShortGap.prevMarker_not_lt_bridge {C : KriegerCoder D} {x : ℤ → A}
    (G : NonShortGap C x) {s a : ℤ} (hs : ∀ i, G.lo = some i → i + D.m.length + D.N ≤ s)
    (ha : (G.lo.bind fun i => if s - 3 * C.n ≤ i then some (i - s) else none) = some a) :
    ¬ -a < D.m.length + D.N := by
  cases hlo : G.lo with
  | none => simp [hlo] at ha
  | some i =>
    have := hs i hlo
    grind

/-- Every non-short gap admits a single periodic witness `p ∈ perSet X C.n` matching `x` across
the entire gap core and pointwise on `[lo, hi]`. -/
private theorem NonShortGap.witness {C : KriegerCoder D} {x : ℤ → A} (G : NonShortGap C x)
    (hx : x ∈ X) :
    ∃ p ∈ perSet X C.n,
      (∀ t, G.InCore t → agreeK C.n (shiftBy t p) (shiftBy t x)) ∧
      (∀ s, (∀ i, G.lo = some i → i ≤ s) → (∀ j, G.hi = some j → s ≤ j) → x s = p s) := by
  have hK := perRadius_ge C.n
  have hex₀ : ∃ t₀, G.InCore t₀ := by
    cases hlo : G.lo with
    | some i => exact ⟨i + C.n, G.inCore_left hlo⟩
    | none =>
      cases hhi : G.hi with
      | some j => exact ⟨j - C.n, G.inCore_right hhi⟩
      | none => exact ⟨0, by simp [InCore, hlo, hhi]⟩
  rcases hex₀ with ⟨t₀, ht₀⟩
  have hIn : ∀ t, G.InCore t → inPerNbhd X C.n (shiftBy t x) := fun t ht =>
    C.inPerNbhd_of_no_marker hx t fun s hs1 hs2 =>
      G.hno s (fun i h => by linarith [ht.1 i h]) (fun j h => by linarith [ht.2 j h])
  rcases C.agreeK_convex ht₀ (fun a b t ha hb h1 h2 =>
      ⟨fun i h => le_trans (ha.1 i h) h1, fun j h => le_trans h2 (hb.2 j h)⟩) hIn
    with ⟨p, hp, hUKp⟩
  have hxp_of : ∀ {s t : ℤ}, G.InCore t → -(perRadius C.n : ℤ) ≤ s - t → s - t ≤ perRadius C.n →
      x s = p s := fun {s t} ht h1 h2 => by
    simpa [shiftBy_apply] using agreeK_apply (hUKp t ht) (d := s - t) h1 h2
  refine ⟨p, hp, hUKp, fun s hsL hsR => ?_⟩
  by_cases h1 : ∃ i, G.lo = some i ∧ s < i + C.n
  · rcases h1 with ⟨i, hlo, hlt⟩
    have := hsL i hlo
    exact hxp_of (G.inCore_left hlo) (by omega) (by omega)
  · by_cases h2 : ∃ j, G.hi = some j ∧ j - C.n < s
    · rcases h2 with ⟨j, hhi, hgt⟩
      have := hsR j hhi
      exact hxp_of (G.inCore_right hhi) (by omega) (by omega)
    · exact hxp_of ⟨fun i hi' => not_lt.mp fun h => h1 ⟨i, hi', h⟩,
        fun j hj' => not_lt.mp fun h => h2 ⟨j, hj', h⟩⟩ (by omega) (by omega)

/-- On the marker prefix and outgoing mixing bridge of a left-bounded non-short gap, `C.codeFun`
writes `D.m` followed by `D.bridge`. -/
private theorem NonShortGap.codeFun_left {C : KriegerCoder D} {x p : ℤ → A} (G : NonShortGap C x)
    {i : ℤ} (hlo : G.lo = some i) (hp : p ∈ perSet X C.n)
    (hUKp : ∀ t, G.InCore t → agreeK C.n (shiftBy t p) (shiftBy t x)) :
    (∀ s : ℤ, (hs1 : i ≤ s) → (hs2 : s < i + D.m.length) →
      C.codeFun x s = D.m[(s - i).toNat]'(by omega)) ∧
    (∀ s : ℤ, (hs1 : i + D.m.length ≤ s) → (hs2 : s < i + D.m.length + D.N) →
      C.codeFun x s =
        (D.bridge (D.m[D.m.length - 1]'(by have := D.hm_closed.choose; omega))
          (C.φ₀ p (i + D.m.length + D.N)))[(s - (i + D.m.length)).toNat]'(by
            rw [D.hblen]; omega)) := by
  have hn_base := C.hn_base
  have hN1 := D.hN1
  have hspan : ∀ s, i ≤ s → s < i + D.m.length + D.N → G.InSpan s := fun s h1 h2 => by
    refine ⟨by simpa [hlo] using h1, fun j hj => ?_⟩
    have := G.hgap i j hlo hj
    omega
  refine ⟨fun s hs1 hs2 => ?_, fun s hs1 hs2 => ?_⟩
  · have hs := hspan s hs1 (by omega)
    rw [G.codeFun_eq_longOut hs, G.prevMarker_eq hs, hlo]
    simp only [Option.bind_some, show s - 3 * C.n ≤ i by omega, ↓reduceIte]
    rw [C.longOut_of_prev_lt_m _ (by omega)]
    congr 1
    omega
  · have hs := hspan s (by omega) hs2
    rw [G.codeFun_eq_longOut hs, G.prevMarker_eq hs, hlo]
    simp only [Option.bind_some, show s - 3 * C.n ≤ i by omega, ↓reduceIte]
    rw [C.longOut_of_prev_lt_bridge _ (by omega) (by omega),
      show i - s + C.n = (i + C.n) - s by omega,
      C.perAt_shiftBy_eq hp (hUKp (i + C.n) (G.inCore_left hlo)), C.hφ₀_sh p hp s]
    simp only [shiftBy_apply, show i - s + D.m.length + D.N + s = i + D.m.length + D.N by omega]
    congr 1
    omega

/-- On the interior of a non-short gap, `C.codeFun x` agrees with `C.φ₀ p`. -/
private theorem NonShortGap.codeFun_interior {C : KriegerCoder D} {x p : ℤ → A}
    (G : NonShortGap C x) (hp : p ∈ perSet X C.n)
    (hUKp : ∀ t, G.InCore t → agreeK C.n (shiftBy t p) (shiftBy t x))
    {s : ℤ} (hs : G.InInterior s) :
    C.codeFun x s = C.φ₀ p s := by
  have hn_base := C.hn_base
  have hN1 := D.hN1
  have hspan : G.InSpan s :=
    ⟨fun i h => le_trans (by omega) (hs.1 i h), fun j h => lt_of_lt_of_le (hs.2 j h) (by omega)⟩
  set pm := G.lo.bind fun i => if s - 3 * C.n ≤ i then some (i - s) else none
  set nm := G.hi.bind fun j => if j ≤ s + 3 * C.n then some (j - s) else none
  have hnm_no : ∀ b, nm = some b → ¬ (1 ≤ b ∧ b ≤ D.N) := fun b hb => by
    simp only [nm, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hb
    rcases hb with ⟨j, hhi, _, rfl⟩
    have := hs.2 j hhi
    omega
  rw [G.codeFun_eq_longOut hspan, G.prevMarker_eq hspan, G.nextMarker_eq hspan,
    C.longOut_interior (hpm := fun _ => G.prevMarker_not_lt_bridge hs.1) (hnm := hnm_no)]
  set d := C.interiorOffset pm nm
  have hd : G.InCore (s + d) := by
    dsimp only [d, interiorOffset]
    cases h1 : pm.bind fun a => if -a < C.n then some (a + C.n) else none with
    | some v =>
      simp only [pm, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
        Option.some.injEq] at h1
      rcases h1 with ⟨a, ⟨i, hlo, _, rfl⟩, _, rfl⟩
      simpa only [Option.getD_some, show s + (i - s + C.n) = i + C.n by omega] using
        G.inCore_left hlo
    | none =>
      cases h2 : nm.bind fun b => if b ≤ C.n then some (b - C.n) else none with
      | some v =>
        simp only [nm, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
          Option.some.injEq] at h2
        rcases h2 with ⟨b, ⟨j, hhi, _, rfl⟩, _, rfl⟩
        simpa only [Option.getD_none, Option.getD_some, show s + (j - s - C.n) = j - C.n by omega]
          using G.inCore_right hhi
      | none =>
        simp only [Option.getD_none, add_zero]
        refine ⟨fun i hlo => ?_, fun j hhi => ?_⟩
        · simp only [pm, hlo, Option.bind_some] at h1
          by_contra hlt
          simp only [show s - 3 * C.n ≤ i by omega, ↓reduceIte, Option.bind_some,
            show -(i - s) < C.n by omega, reduceCtorEq] at h1
        · simp only [nm, hhi, Option.bind_some] at h2
          by_contra hlt
          simp only [show j ≤ s + 3 * C.n by omega, ↓reduceIte, Option.bind_some,
            show j - s ≤ C.n by omega, reduceCtorEq] at h2
  rw [show d = (s + d) - s by omega, C.perAt_shiftBy_eq hp (hUKp (s + d) hd), C.hφ₀_sh p hp s]
  simp

/-- On the incoming mixing bridge of a right-bounded non-short gap, `C.codeFun` writes
`D.bridge`. -/
private theorem NonShortGap.codeFun_right {C : KriegerCoder D} {x p : ℤ → A} (G : NonShortGap C x)
    {j : ℤ} (hhi : G.hi = some j) (hp : p ∈ perSet X C.n)
    (hUKp : ∀ t, G.InCore t → agreeK C.n (shiftBy t p) (shiftBy t x))
    {s : ℤ} (hs1 : j - D.N ≤ s) (hs2 : s < j) :
    C.codeFun x s =
      (D.bridge (C.φ₀ p (j - D.N - 1)) (D.m[0]'D.hm_closed.choose))[
        (s - (j - D.N)).toNat]'(by rw [D.hblen]; omega) := by
  have hn_base := C.hn_base
  have hsL : ∀ i, G.lo = some i → i + D.m.length + D.N ≤ s := fun i hi' => by
    have := G.hgap i j hi' hhi
    omega
  have hspan : G.InSpan s :=
    ⟨fun i hi' => le_trans (by omega) (hsL i hi'), by simpa [hhi] using hs2⟩
  rw [G.codeFun_eq_longOut hspan, G.prevMarker_eq hspan, G.nextMarker_eq hspan, hhi]
  simp only [Option.bind_some, show j ≤ s + 3 * C.n by omega, ↓reduceIte]
  rw [C.longOut_of_next_le_N (hpm := fun _ => G.prevMarker_not_lt_bridge hsL) (hb := by omega),
    show j - s - C.n = (j - C.n) - s by omega,
    C.perAt_shiftBy_eq hp (hUKp (j - C.n) (G.inCore_right hhi)), C.hφ₀_sh p hp s]
  simp only [shiftBy_apply, show j - s - D.N - 1 + s = j - D.N - 1 by omega]
  congr 1
  omega

/-- Every coordinate `s : ℤ` of `x` falls into either a short marker gap (`< 3n`) or a
`NonShortGap C x` spanning `s`. -/
private theorem gap_cases (C : KriegerCoder D) (x : ℤ → A) (s : ℤ) :
    (∃ i j : ℤ, i ≤ s ∧ s < j ∧ j - i < 3 * C.n ∧ C.F (shiftBy i x) ∧ C.F (shiftBy j x) ∧
      ∀ t, i < t → t < j → ¬ C.F (shiftBy t x)) ∨
    ∃ G : NonShortGap C x, G.InSpan s := by
  classical
  have hleft : ∃ lo : Option ℤ, (∀ i, lo = some i → i ≤ s ∧ C.F (shiftBy i x)) ∧
      (∀ t, (∀ i, lo = some i → i < t) → t ≤ s → ¬ C.F (shiftBy t x)) := by
    by_cases hL : ∃ i : ℤ, i ≤ s ∧ C.F (shiftBy i x)
    · have hexL : ∃ d : ℕ, C.F (shiftBy (s - d) x) :=
        let ⟨i, hi, hFi⟩ := hL
        ⟨(s - i).toNat, by rwa [show s - ((s - i).toNat : ℤ) = i by omega]⟩
      refine ⟨some (s - Nat.find hexL), fun i hi => ?_, fun t ht1 ht2 hFt => ?_⟩
      · cases Option.some.inj hi
        exact ⟨by omega, Nat.find_spec hexL⟩
      · have := ht1 _ rfl
        exact Nat.find_min hexL (m := (s - t).toNat) (by omega)
          (by rwa [show s - ((s - t).toNat : ℤ) = t by omega])
    · push Not at hL
      exact ⟨none, by simp, fun t _ ht => hL t ht⟩
  have hright : ∃ hi : Option ℤ, (∀ j, hi = some j → s < j ∧ C.F (shiftBy j x)) ∧
      (∀ t, s < t → (∀ j, hi = some j → t < j) → ¬ C.F (shiftBy t x)) := by
    by_cases hR : ∃ j : ℤ, s < j ∧ C.F (shiftBy j x)
    · have hexR : ∃ d : ℕ, 1 ≤ d ∧ C.F (shiftBy (s + d) x) :=
        let ⟨j, hj, hFj⟩ := hR
        ⟨(j - s).toNat, by omega, by rwa [show s + ((j - s).toNat : ℤ) = j by omega]⟩
      refine ⟨some (s + Nat.find hexR), fun j hj => ?_, fun t ht1 ht2 hFt => ?_⟩
      · cases Option.some.inj hj
        exact ⟨by have := (Nat.find_spec hexR).left; omega, (Nat.find_spec hexR).right⟩
      · have := ht2 _ rfl
        exact Nat.find_min hexR (m := (t - s).toNat) (by omega)
          ⟨by omega, by rwa [show s + ((t - s).toNat : ℤ) = t by omega]⟩
    · push Not at hR
      exact ⟨none, by simp, fun t ht _ => hR t ht⟩
  rcases hleft with ⟨lo, hlo, hnoL⟩
  rcases hright with ⟨hi, hhi, hnoR⟩
  have hno : ∀ t, (∀ i, lo = some i → i < t) → (∀ j, hi = some j → t < j) → ¬ C.F (shiftBy t x) :=
    fun t h1 h2 => if hts : t ≤ s then hnoL t h1 hts else hnoR t (by omega) h2
  by_cases hshort : ∃ i j, lo = some i ∧ hi = some j ∧ j - i < 3 * C.n
  · rcases hshort with ⟨i, j, rfl, rfl, hgap⟩
    exact Or.inl ⟨i, j, (hlo i rfl).1, (hhi j rfl).1, hgap, (hlo i rfl).2, (hhi j rfl).2,
      fun t h1 h2 => hno t (by simp [h1]) (by simp [h2])⟩
  · exact Or.inr ⟨⟨lo, hi, fun i h => (hlo i h).2, fun j h => (hhi j h).2,
      fun i j hi' hj' => not_lt.mp fun hlt => hshort ⟨i, j, hi', hj', hlt⟩, hno⟩,
      fun i h => (hlo i h).1, fun j h => (hhi j h).1⟩

/-- At every marker position `j`, the encoded sequence writes the marker word `D.m`. -/
private theorem marker_block (C : KriegerCoder D) {x : ℤ → A} (hx : x ∈ X) (j : ℤ)
    (hFj : C.F (shiftBy j x)) :
    block (C.codeFun x) j D.m.length = D.m := by
  have hn_base := C.hn_base
  rcases C.gap_cases x j with ⟨i, j', hi, hj', hgap, hFi, hFj', hno⟩ | ⟨G, hspan⟩
  · have hij : i = j := eq_of_le_of_not_lt hi fun h => hno j h hj' hFj
    subst hij
    rcases C.codeFun_shortGap hx (by omega) hgap hFi hFj' hno with ⟨hLge, _, heval⟩
    have hsw := C.shortWord_spec hLge
      ⟨X.block_mem_language hx i (j' - i).toNat, length_block _ _ _⟩
    refine (List.ext_getElem (by simp [hsw.left]; omega) fun k hk₁ _ => ?_).trans hsw.2.2.1
    have hk : k < D.m.length := by simpa using hk₁
    rw [getElem_block, List.getElem_take, heval (i + k) (by omega) (by omega)]
    congr 1
    omega
  · have hlo_j : G.lo = some j := by
      cases hlo : G.lo with
      | none => exact (G.hno j (by simp [hlo]) hspan.2 hFj).elim
      | some i =>
        have hi := hspan.1 i hlo
        exact congrArg some (eq_of_le_of_not_lt hi fun h =>
          G.hno j (by simpa [hlo] using h) hspan.2 hFj)
    rcases G.witness hx with ⟨p, hp, hUKp, _⟩
    refine List.ext_getElem (by simp) fun k hk₁ _ => ?_
    have hk : k < D.m.length := by simpa using hk₁
    rw [getElem_block, (G.codeFun_left hlo_j hp hUKp).1 (j + k) (by omega) (by omega)]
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
  rw [mem_markovShift]
  intro s
  rcases C.gap_cases x s with ⟨i, j, hi, hj, hgap, hFi, hFj, hno⟩ | ⟨G, hspan⟩
  · rcases C.codeFun_shortGap hx (by omega) hgap hFi hFj hno with ⟨hLge, hlen, heval⟩
    have hsw := C.shortWord_spec hLge ⟨X.block_mem_language hx i (j - i).toNat, length_block _ _ _⟩
    rw [heval s hi hj]
    by_cases hlast : s + 1 < j
    · rw [heval (s + 1) (by omega) hlast]
      simpa [show (s + 1 - i).toNat = (s - i).toNat + 1 by omega] using
        hsw.2.1 (s - i).toNat (by rw [hlen]; omega)
    · rw [show s + 1 = j by omega, hmarker_0 j hFj]
      simpa [show (s - i).toNat = (C.shortWord (j - i).toNat (block x i (j - i).toNat)).length - 1
        by rw [hlen]; omega] using hsw.2.2.2.2.choose_spec
  · rcases G.witness hx with ⟨p, hp, hUKp, _⟩
    by_cases h1 : ∃ i, G.lo = some i ∧ s < i + D.m.length + D.N
    · rcases h1 with ⟨i, hlo, hs1⟩
      have hi := hspan.1 i hlo
      rcases G.codeFun_left hlo hp hUKp with ⟨hm_eq, hb1_eq⟩
      by_cases ha : s + 1 < i + D.m.length
      · rw [hm_eq s hi (by omega), hm_eq (s + 1) (by omega) ha]
        simpa [show (s + 1 - i).toNat = (s - i).toNat + 1 by omega] using
          D.hm_closed.choose_spec.left (s - i).toNat (by omega)
      · by_cases hb : s < i + D.m.length
        · rw [hm_eq s hi hb, hb1_eq (s + 1) (by omega) (by omega)]
          simpa [show (s - i).toNat = D.m.length - 1 by omega,
            show (s + 1 - (i + D.m.length)).toNat = 0 by omega] using bridge_first D _ _
        · by_cases hc : s + 1 < i + D.m.length + D.N
          · rw [hb1_eq s (by omega) (by omega), hb1_eq (s + 1) (by omega) hc]
            simpa [show (s + 1 - (i + D.m.length)).toNat = (s - (i + D.m.length)).toNat + 1 by
              omega] using bridge_step D _ _ (k := (s - (i + D.m.length)).toNat) (by omega)
          · have hjoin := G.codeFun_interior hp hUKp (s := i + D.m.length + D.N)
              ⟨by simp [hlo], fun j hj => by
                have := G.hgap i j hlo hj
                omega⟩
            rw [hb1_eq s (by omega) hs1, show s + 1 = i + D.m.length + D.N by omega, hjoin]
            simpa [show (s - (i + D.m.length)).toNat = D.N - 1 by omega] using bridge_last D _ _
    · by_cases h2 : ∃ j, G.hi = some j ∧ j - D.N ≤ s + 1
      · rcases h2 with ⟨j, hhi, hs2⟩
        have hj := hspan.2 j hhi
        by_cases ha : s < j - D.N
        · have hjoin := G.codeFun_interior hp hUKp (s := j - D.N - 1)
            ⟨fun i hi' => by
              have := G.hgap i j hi' hhi
              omega, by simp [hhi]⟩
          rw [show s = j - D.N - 1 by omega, hjoin,
            G.codeFun_right hhi hp hUKp (s := j - D.N - 1 + 1) (by omega) (by omega)]
          simpa [show (j - D.N - 1 + 1 - (j - D.N)).toNat = 0 by omega] using bridge_first D _ _
        · by_cases hb : s + 1 < j
          · rw [G.codeFun_right hhi hp hUKp (by omega) hj,
              G.codeFun_right hhi hp hUKp (by omega) hb]
            simpa [show (s + 1 - (j - D.N)).toNat = (s - (j - D.N)).toNat + 1 by omega] using
              bridge_step D _ _ (k := (s - (j - D.N)).toNat) (by omega)
          · rw [G.codeFun_right hhi hp hUKp (by omega) hj, show s + 1 = j by omega,
              hmarker_0 j (G.hhi j hhi)]
            simpa [show (s - (j - D.N)).toNat = D.N - 1 by omega] using bridge_last D _ _
      · push Not at h1 h2
        rw [G.codeFun_interior hp hUKp ⟨h1, fun j hj => lt_trans (by omega) (h2 j hj)⟩,
            G.codeFun_interior hp hUKp ⟨fun i hi => le_trans (h1 i hi) (by omega), h2⟩]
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
    grind
  have h_uR := hslice_m (by omega) D.hm_uR
  rcases C.gap_cases x s with ⟨i, j, hi, hj, hgap, hFi, hFj, hno⟩ | ⟨G, hspan⟩
  · have h1 : i + D.m.length ≤ s := isUnbordered_no_overlap D.hm_unbordered
      (C.marker_block hx i hFi) hblk (lt_of_le_of_ne hi fun heq => hnotF (heq ▸ hFi))
    have h2 : s + D.m.length ≤ j :=
      isUnbordered_no_overlap D.hm_unbordered hblk (C.marker_block hx j hFj) hj
    rcases C.codeFun_shortGap hx (by omega) hgap hFi hFj hno with ⟨hLge, hlen, heval⟩
    let L := (j - i).toNat
    have hsw := C.shortWord_spec hLge ⟨X.block_mem_language hx i L, length_block _ _ _⟩
    have hpad : C.pad = D.m.length + 2 * D.N := rfl
    rcases D.hcode_mem (by omega) _
        (C.henc_mem L hLge (block x i L) ⟨X.block_mem_language hx i L, length_block _ _ _⟩)
      with ⟨hclen, _, _, hc_noU⟩
    let M := D.D + 1 + D.a.length
    have hR : M ≤ D.R * D.u.length := le_trans (le_max_right _ _) D.hR_large
    let offC : ℕ := (s + D.offU - (i + D.m.length + D.N)).toNat
    have hslice : ((C.encode L (block x i L)).drop offC).take M =
        block (C.codeFun x) (s + D.offU) M := by
      refine List.ext_getElem ?_ fun k hk₁ _ => ?_
      · rw [List.length_take, List.length_drop, length_block, hclen]
        omega
      · have hk : k < M := (by simpa using hk₁ : k < M ∧ _).left
        have hlt_pad : offC + k < L - C.pad := by omega
        have hget := congrArg (fun l => l[offC + k]?) hsw.2.2.2.1
        rw [List.getElem?_take_of_lt hlt_pad, List.getElem?_drop,
          List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (hclen.symm ▸ hlt_pad)] at hget
        rw [List.getElem_take, List.getElem_drop, getElem_block,
          heval (s + D.offU + k) (by omega) (by omega), ← Option.some.inj hget]
        congr 1
        omega
    exact hc_noU offC (hclen.symm ▸ (by omega : offC + M ≤ L - C.pad))
      (hslice.symm ▸ occursIn_periodicSeq_of_block_eq_uR D hR h_uR)
  · have hlo_le : ∀ i, G.lo = some i → i + D.m.length ≤ s := fun i hlo =>
      isUnbordered_no_overlap D.hm_unbordered (C.marker_block hx i (G.hlo i hlo)) hblk
        (lt_of_le_of_ne (hspan.1 i hlo) fun heq => hnotF (heq ▸ G.hlo i hlo))
    have hhi_le : ∀ j, G.hi = some j → s + D.m.length ≤ j := fun j hhi =>
      isUnbordered_no_overlap D.hm_unbordered hblk (C.marker_block hx j (G.hhi j hhi))
        (hspan.2 j hhi)
    have hlo_N : ∀ {t : ℤ}, s + D.N ≤ t → ∀ i, G.lo = some i → i + D.m.length + D.N ≤ t :=
      fun ht i h => by
        have := hlo_le i h
        omega
    have hhi_N : ∀ {t : ℤ}, t + D.N < s + D.m.length → ∀ j, G.hi = some j → t < j - D.N :=
      fun ht j h => by
        have := hhi_le j h
        omega
    rcases G.witness hx with ⟨p, hp, hUKp, _⟩
    have hcontra : ∀ sa, block (C.codeFun x) sa D.a.length = D.a →
        (∀ k < D.a.length, G.InInterior (sa + k)) → False := fun sa ha_blk ha_in => by
      rcases hp.right with ⟨q, _, _, hlp⟩
      have hu_in : ∀ k < D.R * D.u.length, G.InInterior (s + D.offU + k) := fun k hk =>
        ⟨hlo_N (by omega), hhi_N (by omega)⟩
      exact not_uR_and_a_in_periodic D (C.hφ₀_lp p hp q hlp) (C.hφ₀_safe p hp q hlp)
        (((block_eq_iff _ _ _ _ _).mpr fun k hk =>
          (G.codeFun_interior hp hUKp (hu_in k hk)).symm).trans h_uR)
        (((block_eq_iff _ _ _ _ _).mpr fun k hk =>
          (G.codeFun_interior hp hUKp (ha_in k hk)).symm).trans ha_blk)
    by_cases hL_in : ∀ i, G.lo = some i → i + D.m.length + D.N ≤ s + D.offL
    · exact hcontra (s + D.offL) (hslice_m (by omega) D.hm_aL) fun k hk =>
        ⟨fun i h => le_trans (hL_in i h) (by omega), hhi_N (by omega)⟩
    · push Not at hL_in
      rcases hL_in with ⟨i, hlo, hlt⟩
      exact hcontra (s + D.offR) (hslice_m (by omega) D.hm_aR) fun k hk =>
        ⟨hlo_N (by omega), fun j h => by
          have := G.hgap i j hlo h
          omega⟩

/-- `C.codeFun` defines an injective sliding block code from `X` into `markovShift T`. -/
private theorem embeds_markovShift (C : KriegerCoder D) : X.Embeds (markovShift T) := by
  have hn_base := C.hn_base
  let φ : ShiftHom X (markovShift T) :=
    { toFun := fun x => ⟨C.codeFun x.val, C.codeFun_mem_markovShift x.property⟩
      isSlidingBlockCode' := ⟨C.windowRadius, C.windowRadius, fun x y i j hblk => by
        apply C.localOut_window
        have hlen : C.windowRadius + C.windowRadius + 1 = 2 * C.windowRadius + 1 := by omega
        rw [hlen] at hblk
        grind⟩ }
  refine X.embeds_iff_exists_injective.mpr ⟨φ, fun x₁ x₂ heq => Subtype.ext ?_⟩
  have hφeq : C.codeFun x₁.val = C.codeFun x₂.val := congrArg Subtype.val heq
  have hF_iff : ∀ t : ℤ, C.F (shiftBy t x₁.val) ↔ C.F (shiftBy t x₂.val) := fun t => by
    rw [← C.marker_recovery x₁.property t, ← C.marker_recovery x₂.property t, hφeq]
  have hper_decode : ∀ {p₁ p₂ : ℤ → A}, p₁ ∈ perSet X C.n → p₂ ∈ perSet X C.n → ∀ a : ℤ,
      (∀ t : ℤ, a ≤ t → t < a + 2 * C.n → C.φ₀ p₁ t = C.φ₀ p₂ t) → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ a hag
    rcases hp₁.right with ⟨q₁, _, hq₁n, hlp₁⟩
    rcases hp₂.right with ⟨q₂, _, hq₂n, hlp₂⟩
    exact C.hφ₀_inj hp₁ hp₂ (isPeriodic_eq_of_block_eq_add
      (C.hφ₀_lp p₁ hp₁ q₁ hlp₁).left (C.hφ₀_lp p₂ hp₂ q₂ hlp₂).left a
      ((block_eq_iff _ _ _ _ _).mpr fun k hk => hag (a + k) (by omega) (by omega)))
  funext s
  rcases C.gap_cases x₁.val s with ⟨i, j, hi, hj, hgap, hFi, hFj, hno⟩ | ⟨G, hspan⟩
  · rcases C.codeFun_shortGap x₁.property (by omega) hgap hFi hFj hno with ⟨hLge, hlen₁, he₁⟩
    rcases C.codeFun_shortGap x₂.property (by omega) hgap ((hF_iff i).mp hFi) ((hF_iff j).mp hFj)
      (fun t h1 h2 => mt (hF_iff t).mpr (hno t h1 h2)) with ⟨_, hlen₂, he₂⟩
    let L := (j - i).toNat
    have hsw_eq : C.shortWord L (block x₁.val i L) = C.shortWord L (block x₂.val i L) := by
      refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun k hk₁ _ => ?_
      have hk : k < L := by grind
      simpa [show (i + k - i).toNat = k by omega] using
        (he₁ (i + k) (by omega) (by omega)).symm.trans
          ((congrFun hφeq (i + k)).trans (he₂ (i + k) (by omega) (by omega)))
    have hsw₁ := C.shortWord_spec hLge ⟨X.block_mem_language x₁.property i L, length_block _ _ _⟩
    have hsw₂ := C.shortWord_spec hLge ⟨X.block_mem_language x₂.property i L, length_block _ _ _⟩
    have hblk_eq : block x₁.val i L = block x₂.val i L :=
      C.henc_inj L hLge ⟨X.block_mem_language x₁.property i L, length_block _ _ _⟩
        ⟨X.block_mem_language x₂.property i L, length_block _ _ _⟩
        (by rw [← hsw₁.2.2.2.1, ← hsw₂.2.2.2.1, hsw_eq])
    have hcoord := (block_eq_iff _ _ _ _ _).mp hblk_eq (s - i).toNat (by dsimp only [L]; omega)
    rwa [show i + ((s - i).toNat : ℤ) = s by omega] at hcoord
  · let G₂ := G.of_iff hF_iff
    rcases G.witness x₁.property with ⟨p₁, hp₁, hUK₁, hx₁p⟩
    rcases G₂.witness x₂.property with ⟨p₂, hp₂, hUK₂, hx₂p⟩
    have hanchor : ∃ a : ℤ, ∀ t, a ≤ t → t < a + 2 * C.n → G.InInterior t := by
      cases hlo : G.lo with
      | some i =>
        refine ⟨i + D.m.length + D.N, fun t ht1 ht2 => ⟨by simp [hlo, ht1], fun j hj => ?_⟩⟩
        have := G.hgap i j hlo hj
        omega
      | none =>
        cases hhi : G.hi with
        | some j => exact ⟨j - D.N - 2 * C.n, fun t ht1 ht2 => ⟨by simp [hlo], by grind⟩⟩
        | none => exact ⟨0, fun _ _ _ => ⟨by simp [hlo], by simp [hhi]⟩⟩
    rcases hanchor with ⟨a, ha⟩
    have hp12 : p₁ = p₂ := hper_decode hp₁ hp₂ a fun t ht1 ht2 =>
      (G.codeFun_interior hp₁ hUK₁ (ha t ht1 ht2)).symm.trans
        ((congrFun hφeq t).trans (G₂.codeFun_interior hp₂ hUK₂ (ha t ht1 ht2)))
    rw [hx₁p s hspan.1 (fun j h => (hspan.2 j h).le),
      hx₂p s hspan.1 (fun j h => (hspan.2 j h).le), hp12]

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
  refine ⟨X.properlyEmbeds_imp_of_isMixing_isSFT hMix hSFT, fun ⟨hEnt, hPer⟩ => ?_⟩
  by_cases hXne : (X : Set (ℤ → A)).Nonempty
  · rcases Y.exists_equiv_essential_markovShift hSFT with ⟨V, _, T, hEss, ⟨e⟩⟩
    have hEntT : X.topEntropy < (markovShift T).topEntropy := e.topEntropy_eq ▸ hEnt
    rcases exists_markerCodeData hEss (e.isMixing_iff.mp hMix) hXne hEntT with ⟨D⟩
    rcases exists_kriegerCoder D hXne (fun p hp => e.leastPeriodCount_eq p ▸ hPer p hp) with ⟨C⟩
    rcases C.embeds_markovShift with ⟨W, hWsub, ⟨ef⟩⟩
    refine (X.properlyEmbeds_iff_of_equiv e).mpr ⟨W, ⟨hWsub, fun hsup => ?_⟩, ⟨ef⟩⟩
    have him : W = markovShift T := SetLike.ext' (Set.Subset.antisymm hWsub hsup)
    exact (ne_of_lt hEntT) (him ▸ ef.topEntropy_eq)
  · have hXe : (X : Set (ℤ → A)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hXne
    have hYne : (Y : Set (ℤ → B)).Nonempty := by
      by_contra hYn
      rw [(Subshift.topEntropy_eq_bot_iff X).mpr hXe,
        (Subshift.topEntropy_eq_bot_iff Y).mpr (Set.not_nonempty_iff_eq_empty.mp hYn)] at hEnt
      exact lt_irrefl _ hEnt
    rcases hYne with ⟨y₀, hy₀⟩
    have hEmpty : ∀ x : X, False := fun x => by
      have : x.val ∈ (∅ : Set (ℤ → A)) := hXe ▸ x.property
      exact this
    refine X.properlyEmbeds_iff_exists_injective_not_surjective.mpr
      ⟨⟨fun x => (hEmpty x).elim, ⟨0, 0, fun x => (hEmpty x).elim⟩⟩,
        fun x => (hEmpty x).elim, fun hsurj => ?_⟩
    rcases hsurj ⟨y₀, hy₀⟩ with ⟨x, _⟩
    exact hEmpty x

section BoundaryExample

/-- The reducible shift of finite type over `Fin 3` obtained as the disjoint union of the full
two-shift on `{0, 1}` with the isolated fixed point `2^∞`. -/
def fullTwoShiftWithFixedPoint : Subshift (Fin 3) :=
  markovShift fun a b : Fin 3 => (a.val < 2 ∧ b.val < 2) ∨ (a.val = 2 ∧ b.val = 2)

@[simp, scoped grind =] theorem mem_fullTwoShiftWithFixedPoint {x : ℤ → Fin 3} :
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
  have hfixed : (fun _ : ℤ => (2 : Fin 3)) ∈ fullTwoShiftWithFixedPoint := by grind
  have hzero : (fun _ : ℤ => (0 : Fin 3)) ∈ fullTwoShiftWithFixedPoint := by grind
  have hnotMix : ¬ fullTwoShiftWithFixedPoint.IsMixing := by
    intro hMix
    rcases hMix [0] ⟨fun _ => 0, hzero, 0, by simp [block]⟩
      [2] ⟨fun _ => 2, hfixed, 0, by simp [block]⟩ with ⟨N, hN⟩
    rcases hN N le_rfl with ⟨w, _, hmem⟩
    let u : List (Fin 3) := [0] ++ w ++ [2]
    have hwalk : IsWalk (fun a b : Fin 3 => (a.val < 2 ∧ b.val < 2) ∨ (a.val = 2 ∧ b.val = 2)) u :=
      isWalk_of_mem_language_markovShift hmem
    have hall : ∀ k : ℕ, (hk : k < u.length) → (u[k]'hk).val < 2 := by
      intro k
      induction k with
      | zero => exact fun _ => by simp [u]
      | succ k ih =>
        intro hk
        have := ih (by omega)
        rcases hwalk k hk with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    have hlast := hall (u.length - 1) (by simp [u])
    simp [u, List.getElem_append_right] at hlast
  let emb : ShiftHom (Subshift.fullShift (Fin 2)) fullTwoShiftWithFixedPoint :=
    ShiftHom.ofOneBlock Fin.castSucc fun x _ =>
      mem_fullTwoShiftWithFixedPoint.mpr fun i => Or.inl ⟨(x i).isLt, (x (i + 1)).isLt⟩
  have hemb_inj : Function.Injective emb := by
    intro x₁ x₂ h
    refine Subtype.ext <| funext fun i => Fin.castSucc_inj.mp ?_
    simpa only [emb, ShiftHom.ofOneBlock_apply, Function.comp_apply] using
      congrFun (congrArg Subtype.val h) i
  have hEmb : (Subshift.fullShift (Fin 2)).ProperlyEmbeds fullTwoShiftWithFixedPoint :=
    Subshift.properlyEmbeds_iff_exists_injective_not_surjective.mpr ⟨emb, hemb_inj, fun hsurj => by
      rcases hsurj ⟨fun _ => 2, hfixed⟩ with ⟨x, hx⟩
      have h0 := congrFun (congrArg Subtype.val hx) 0
      simp only [emb, ShiftHom.ofOneBlock_apply, Function.comp_apply] at h0
      have := (x.val 0).isLt
      grind⟩
  let fixedSub : Subshift (Fin 3) := markovShift fun a b : Fin 3 => a = 2 ∧ b = 2
  have hconst : ∀ y ∈ fullTwoShiftWithFixedPoint, ∀ i : ℤ, (y i).val < 2 ↔ (y 0).val < 2 := by
    intro y hy i
    rw [mem_fullTwoShiftWithFixedPoint] at hy
    induction i using Int.induction_on with
    | zero => exact Iff.rfl
    | succ k ih =>
      have := hy (k : ℤ)
      omega
    | pred k ih =>
      have := sub_add_cancel (-(k : ℤ)) 1 ▸ hy (-(k : ℤ) - 1)
      omega
  have hunion : fullTwoShiftWithFixedPoint = emb.image.union fixedSub := by
    ext y
    rw [Subshift.mem_union, emb.mem_image]
    refine ⟨fun hy => ?_, ?_⟩
    · by_cases h0 : (y 0).val < 2
      · exact Or.inl ⟨⟨fun i => ⟨(y i).val, (hconst y hy i).mpr h0⟩, Subshift.mem_fullShift _⟩, by
          rw [ShiftHom.ofOneBlock_apply]
          exact funext fun _ => Fin.ext rfl⟩
      · have h2 : ∀ i, y i = 2 := fun i => Fin.ext <| by
          have := (hconst y hy i).not.mpr h0
          have := (y i).isLt
          omega
        exact Or.inr (mem_markovShift.mpr fun i => ⟨h2 i, h2 (i + 1)⟩)
    · rintro (⟨x, rfl⟩ | hy)
      · exact (emb x).property
      · exact (funext fun i => (mem_markovShift.mp hy i).left : y = fun _ => 2) ▸ hfixed
  have hfullEnt : (Subshift.fullShift (Fin 2)).topEntropy = ((Real.log 2 : ℝ) : WithBot ℝ) := by
    simp [Subshift.topEntropy_fullShift]
  have htargetEnt : fullTwoShiftWithFixedPoint.topEntropy = ((Real.log 2 : ℝ) : WithBot ℝ) := by
    rcases emb.exists_equiv_image_of_injective hemb_inj with ⟨e⟩
    have hfixEnt : fixedSub.topEntropy = ((0 : ℝ) : WithBot ℝ) :=
      Subshift.topEntropy_of_finite ⟨fun _ => 2, mem_markovShift.mpr fun _ => ⟨rfl, rfl⟩⟩
        ((Set.finite_singleton (fun _ : ℤ => (2 : Fin 3))).subset fun y hy =>
          funext fun i => (mem_markovShift.mp hy i).left)
    rw [hunion, Subshift.topEntropy_union, ← e.topEntropy_eq, hfullEnt, hfixEnt, ← WithBot.coe_max]
    exact congrArg _ (max_eq_left (Real.log_nonneg (by norm_num)))
  exact ⟨markovShift_isSFT _, hnotMix, hEmb, hfullEnt.trans htargetEnt.symm, hfullEnt⟩

end BoundaryExample

end

end Cslib.SymbolicDynamics
