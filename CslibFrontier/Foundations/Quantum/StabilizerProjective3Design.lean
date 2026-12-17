/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.ClassicalShadows
public import CslibFrontier.Foundations.Quantum.StabilizerCode
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `n`-Qubit Stabilizer States Form a Projective 3-Design (Kueng–Gross 2015)

This module proves ([KuengGross2015], arXiv:1510.02767v1, Corollary 1(2) for `d = 2`, p. 2) that
for every `n : ℕ`, the uniform ensemble over all `2^n ∏_{j=1}^n (2^j + 1)` distinct unit `n`-qubit
stabilizer states forms an exact projective 3-design (`Cslib.Quantum.Projective3Design`) on
`(ℂ^2)^{⊗ n}`:

1. **Isotropic and Lagrangian subspaces (`IsIsotropic`, `IsLagrangian`, `LagrangianSubspace`,
   `card_lagrangian_containing`):**
   Using symplectic duality (`finrank_sympOrth_add_finrank`) and `isotropic_finrank_le` from
   `StabilizerNullity`, double counting over `(k + 1)`-dim isotropic extensions proves that every
   `k`-dimensional isotropic subspace `I ≤ PauliVec n` lies in exactly
   `∏_{j=0}^{n-k-1} (2^{j+1} + 1)` Lagrangian subspaces (`k ≤ n`).
2. **Compatible sign maps and exact stabilizer count (`CompatibleSign`, `UnitStabilizerLabel`,
   `stabilizerStates_card`):**
   Using the exact Hermitian Pauli multiplication phase `pauliMulPhase` (`hermPauliOp_mul`) and
   shared ordered Pauli products (`pauliListProd`) from `StabilizerNullity`, every isotropic
   subspace `S ≤ PauliVec n` admits `2^{dim S}` sign assignments `χ : S → Bool` compatible with
   `P_p P_q = β(p, q) P_{p+q}`, giving the total count `2^n ∏_{j=0}^{n-1} (2^{j+1} + 1)` matching
   [KuengGross2015], Proposition 2, Eq. (25) (p. 9). Character orthogonality over
   `CompatibleSign S` annihilates every triple `(a, b, c) ∈ S³` except `a + b + c = 0`, where the
   averaged sign equals `β(a, b)`.
3. **Rank-1 stabilizer projectors, injectivity, eigen-equations, and `StabilizerNullity` bridge
   (`stabilizerProjector`, `stabilizerVec`, `stabilizerProjector_injective`,
   `pureState_stabilizerVec_injective`, `hermPauliOp_mulVec_stabilizerVec`,
   `stabilizerSubspace_stabilizerVec`, `stabilizerNullity_stabilizerVec`):**
   Each `L : UnitStabilizerLabel n` uniquely determines a Hermitian, idempotent, trace-1 projector
   `P_L = 2^{-n} ∑_{p ∈ S} (-1)^{χ(p)} hermPauliOp p` and unit state vector `stabilizerVec L` with
   `pureState (stabilizerVec L) = stabilizerProjector L`, satisfying the simultaneous Pauli
   eigen-equations `hermPauliOp p *ᵥ ψ_L = (-1)^{χ(p)} ψ_L` for all `p ∈ S` ([KuengGross2015],
   Theorem 3, pp. 5–6, Eqs. (13)–(14)), with `stabilizerSubspace (stabilizerVec L) = S` and
   `stabilizerNullity (stabilizerVec L) = 0`.
4. **Pauli expansion of `∑_{π ∈ S_3} permOperator 3 π` and Kueng–Gross 3rd moment
   (`stabilizerStates_thirdMoment`, `stabilizerStatesProjective3Design`):**
   [KuengGross2015] characterizes complex projective `t`-designs via the Welch bound on the frame
   potential (Definition 1 Eq. (1), Theorem 1 Eqs. (2)–(3), Theorem 2 Eqs. (4)–(5), Corollary 1(2),
   pp. 2, 9–10), which is equivalent to matching the Haar third tensor moment on
   `Sym^3((ℂ^2)^{⊗ n})` (`Projective3Design.thirdMoment`). Expanding the six permutation operators
   in `Equiv.Perm (Fin 3)` via the Pauli SWAP identity cancels all anticommuting pairs between the
   two 3-cycles and matches the averaged stabilizer third moment term-by-term for every `n : ℕ`.

## Main definitions

* `Cslib.Quantum.IsIsotropic`, `Cslib.Quantum.IsLagrangian`, `Cslib.Quantum.LagrangianSubspace`,
  `Cslib.Quantum.lagrangianCount`: isotropic and Lagrangian subspaces of `(PauliVec n, pauliSymp)`.
* `Cslib.Quantum.CompatibleSign`, `Cslib.Quantum.UnitStabilizerLabel`: compatible sign
  assignments and the canonical label type for all `n`-qubit stabilizer states.
* `Cslib.Quantum.stabilizerCoeff`, `Cslib.Quantum.stabilizerProjector`,
  `Cslib.Quantum.stabilizerVec`: rank-1 stabilizer projectors and extracted unit state vectors.
* `Cslib.Quantum.stabilizerStatesProjective3Design`: exact `Projective3Design` witness on
  `Fin n → Bool` for all `n : ℕ`.

## Main results

* `Cslib.Quantum.card_lagrangian_containing`, `Cslib.Quantum.card_lagrangianSubspace`:
  exact Lagrangian subspace counts above any `k`-dimensional isotropic subspace.
* `Cslib.Quantum.card_compatibleSign`, `Cslib.Quantum.stabilizerStates_card`,
  `Cslib.Quantum.stabilizerProjector_injective`, `Cslib.Quantum.pureState_stabilizerVec_injective`:
  `2^n` compatible signs per Lagrangian subspace, total count `2^n ∏_{j=0}^{n-1} (2^{j+1} + 1)`
  ([KuengGross2015], Proposition 2, Eq. (25), p. 9), and injectivity of
  `L ↦ pureState (stabilizerVec L)`.
* `Cslib.Quantum.pureState_stabilizerVec`, `Cslib.Quantum.norm_stabilizerVec`,
  `Cslib.Quantum.hermPauliOp_mulVec_stabilizerVec`,
  `Cslib.Quantum.stabilizerSubspace_stabilizerVec`,
  `Cslib.Quantum.stabilizerNullity_stabilizerVec`: unit stabilizer state extraction, Pauli
  eigen-equations ([KuengGross2015], Theorem 3, pp. 5–6), and exact identification with
  `StabilizerNullity.stabilizerSubspace`.
* `Cslib.Quantum.stabilizerStates_thirdMoment`: exact third-moment projective 3-design identity
  for all `n : ℕ` ([KuengGross2015], Corollary 1(2), p. 2).

## References

* [R. Kueng and D. Gross, *Qubit stabilizer states are complex projective
  3-designs*][KuengGross2015], arXiv:1510.02767v1, Definition 1 & Theorem 1–2 & Corollary 1(2)
  (p. 2, pp. 9–10), Theorem 3 (pp. 5–6), Proposition 2 Eq. (25) (p. 9).
-/

set_option autoImplicit false

open Matrix Finset Cslib.BitString
open scoped BigOperators ComplexOrder

namespace Cslib.Quantum

public section

/-! ### Section 1: Isotropic and Lagrangian subspaces and exact counting -/

/-- A `ZMod 2`-subspace `S ≤ PauliVec n` is isotropic when `pauliSymp p q = 0` for `p, q ∈ S`. -/
@[expose] def IsIsotropic {n : ℕ} (S : Submodule (ZMod 2) (PauliVec n)) : Prop :=
  S ≤ sympOrth S

/-- Membership form of `IsIsotropic`. -/
theorem isIsotropic_iff {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)} :
    IsIsotropic S ↔ ∀ p ∈ S, ∀ q ∈ S, pauliSymp p q = 0 :=
  Iff.rfl

/-- A `ZMod 2`-subspace `S ≤ PauliVec n` is Lagrangian when it is isotropic of dimension `n`. -/
@[expose] def IsLagrangian {n : ℕ} (S : Submodule (ZMod 2) (PauliVec n)) : Prop :=
  IsIsotropic S ∧ Module.finrank (ZMod 2) S = n

/-- A Lagrangian subspace of `(PauliVec n, pauliSymp)`: an `n`-dimensional isotropic subspace. -/
@[ext]
structure LagrangianSubspace (n : ℕ) where
  /-- The underlying `ZMod 2`-subspace of `PauliVec n`. -/
  carrier : Submodule (ZMod 2) (PauliVec n)
  /-- Proof that `carrier` is Lagrangian. -/
  isLagrangian : IsLagrangian carrier

/-- `LagrangianSubspace n` is finite for every `n : ℕ`. -/
noncomputable instance instFintypeLagrangianSubspace (n : ℕ) : Fintype (LagrangianSubspace n) :=
  have : Finite (LagrangianSubspace n) :=
    Finite.of_injective LagrangianSubspace.carrier fun _ _ h => LagrangianSubspace.ext h
  Fintype.ofFinite _

/-- The exact number `∏_{j=0}^{n-1} (2^{j+1} + 1)` of Lagrangian subspaces of `PauliVec n`. -/
@[expose] def lagrangianCount (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, (2 ^ (j + 1) + 1)

/-- `lagrangianCount n` is strictly positive for all `n : ℕ`. -/
theorem lagrangianCount_pos (n : ℕ) : 0 < lagrangianCount n :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

/-- Recurrence `lagrangianCount (m + 1) = lagrangianCount m * (2^(m + 1) + 1)`. -/
theorem lagrangianCount_succ (m : ℕ) :
    lagrangianCount (m + 1) = lagrangianCount m * (2 ^ (m + 1) + 1) :=
  Finset.prod_range_succ _ m

private lemma sup_span_singleton_eq_of_mem {n : ℕ} {I J : Submodule (ZMod 2) (PauliVec n)}
    (hIJ : I ≤ J) (hdim : Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1)
    {v : PauliVec n} (hvJ : v ∈ J) (hvI : v ∉ I) :
    I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) = J := by
  have hle : I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) ≤ J :=
    sup_le hIJ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvJ))
  have hfr : Module.finrank (ZMod 2) ↥(I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n))) =
      Module.finrank (ZMod 2) J := by
    rw [Submodule.finrank_sup_span_singleton hvI, hdim]
  exact Submodule.eq_of_le_of_finrank_eq hle hfr

open scoped Classical in
private lemma card_sdiff_submodules {n : ℕ} {I W : Submodule (ZMod 2) (PauliVec n)}
    (hIW : I ≤ W) :
    (Finset.univ.filter fun v : PauliVec n => v ∈ W ∧ v ∉ I).card =
      2 ^ Module.finrank (ZMod 2) W - 2 ^ Module.finrank (ZMod 2) I := by
  have hcard : ∀ U : Submodule (ZMod 2) (PauliVec n),
      (Finset.univ.filter fun v : PauliVec n => v ∈ U).card =
        2 ^ Module.finrank (ZMod 2) U := fun U => by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hsub : (Finset.univ.filter fun v : PauliVec n => v ∈ I) ⊆
      (Finset.univ.filter fun v : PauliVec n => v ∈ W) := fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hIW hv
  have heq : (Finset.univ.filter fun v : PauliVec n => v ∈ W ∧ v ∉ I) =
      (Finset.univ.filter fun v : PauliVec n => v ∈ W) \
        (Finset.univ.filter fun v : PauliVec n => v ∈ I) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  rw [heq, Finset.card_sdiff_of_subset hsub, hcard W, hcard I]

open scoped Classical in
private lemma card_submodules_step_fiber {n : ℕ} {I W : Submodule (ZMod 2) (PauliVec n)}
    {J : Submodule (ZMod 2) (PauliVec n)} (hIJ : I ≤ J) (hJW : J ≤ W)
    (hdim : Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1) :
    ((Finset.univ.filter fun v : PauliVec n => v ∈ W ∧ v ∉ I).filter
        fun v => I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) = J).card =
      2 ^ Module.finrank (ZMod 2) I := by
  have hset : ((Finset.univ.filter fun v : PauliVec n => v ∈ W ∧ v ∉ I).filter
        fun v => I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) = J) =
      Finset.univ.filter fun v : PauliVec n => v ∈ J ∧ v ∉ I := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hvI⟩, hfv⟩
      exact ⟨hfv ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v), hvI⟩
    · rintro ⟨hvJ, hvI⟩
      exact ⟨⟨hJW hvJ, hvI⟩, sup_span_singleton_eq_of_mem hIJ hdim hvJ hvI⟩
  rw [hset, card_sdiff_submodules hIJ, hdim, pow_succ]
  omega

open scoped Classical in
private lemma card_submodules_step {n : ℕ} {I W : Submodule (ZMod 2) (PauliVec n)}
    (hIW : I ≤ W) :
    Nat.card { J : Submodule (ZMod 2) (PauliVec n) //
      I ≤ J ∧ J ≤ W ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 } =
      2 ^ (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) I) - 1 := by
  let S := { J : Submodule (ZMod 2) (PauliVec n) //
    I ≤ J ∧ J ≤ W ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 }
  let _ : Fintype S := Fintype.ofFinite _
  let V : Finset (PauliVec n) := Finset.univ.filter fun v => v ∈ W ∧ v ∉ I
  let T : Finset (Submodule (ZMod 2) (PauliVec n)) :=
    (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩
  have hmaps : ∀ v ∈ V, I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) ∈ T := by
    intro v hv
    obtain ⟨hvW, hvI⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_map.mpr
      ⟨⟨_, le_sup_left, sup_le hIW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)),
        Submodule.finrank_sup_span_singleton hvI⟩, Finset.mem_univ _, rfl⟩
  have hsum : V.card = T.card * 2 ^ Module.finrank (ZMod 2) I := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hterm : ∀ J ∈ T,
        (V.filter fun v => I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) = J).card =
          2 ^ Module.finrank (ZMod 2) I := by
      intro J hJ
      obtain ⟨⟨_, hIJ, hJW, hdim⟩, _, rfl⟩ := Finset.mem_map.mp hJ
      exact card_submodules_step_fiber hIJ hJW hdim
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hfact : 2 ^ Module.finrank (ZMod 2) W - 2 ^ Module.finrank (ZMod 2) I =
      (2 ^ (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) I) - 1) *
        2 ^ Module.finrank (ZMod 2) I := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (Submodule.finrank_mono hIW)]
  have hTcard : T.card = Nat.card S := by
    rw [Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]
  rw [hTcard] at hsum
  exact Nat.eq_of_mul_eq_mul_right (by positivity)
    (hsum.symm.trans ((card_sdiff_submodules hIW).trans hfact))

private lemma isIsotropic_of_le_sympOrth_of_finrank_succ {n : ℕ}
    {I J : Submodule (ZMod 2) (PauliVec n)} (hI : IsIsotropic I)
    (hIJ : I ≤ J) (hJW : J ≤ sympOrth I)
    (hdim : Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1) :
    IsIsotropic J := by
  obtain ⟨v, hvJ, hvI⟩ : ∃ v ∈ J, v ∉ I := by
    by_contra hall; push Not at hall
    have := Submodule.finrank_mono (show J ≤ I from hall); omega
  rw [← sup_span_singleton_eq_of_mem hIJ hdim hvJ hvI, isIsotropic_iff]
  intro p hp q hq
  rcases Submodule.mem_sup.mp hp with ⟨p₁, hp₁, _, hp₂, rfl⟩
  rcases Submodule.mem_sup.mp hq with ⟨q₁, hq₁, _, hq₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hp₂ with ⟨cp, rfl⟩
  rcases Submodule.mem_span_singleton.mp hq₂ with ⟨cq, rfl⟩
  rw [pauliSymp_add_left, pauliSymp_add_right, pauliSymp_add_right, pauliSymp_smul_left,
    pauliSymp_smul_right, pauliSymp_smul_right, pauliSymp_smul_left, hI hp₁ q₁ hq₁,
    pauliSymp_comm p₁ v, hJW hvJ p₁ hp₁, hJW hvJ q₁ hq₁, pauliSymp_self]
  ring

open scoped Classical in
private lemma card_lagrangian_step_in_lagrangian {n m : ℕ}
    {I : Submodule (ZMod 2) (PauliVec n)} (hdim : Module.finrank (ZMod 2) I + (m + 1) = n)
    (L : { L : LagrangianSubspace n // I ≤ L.carrier }) :
    Nat.card { J : { J : Submodule (ZMod 2) (PauliVec n) //
        I ≤ J ∧ J ≤ sympOrth I ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 } //
        J.val ≤ L.val.carrier } = 2 ^ (m + 1) - 1 := by
  have hC := card_submodules_step L.property
  rw [L.val.isLagrangian.2, show n - Module.finrank (ZMod 2) I = m + 1 by omega] at hC
  refine (Nat.card_congr
    { toFun := fun J => ⟨J.val.val, J.val.property.1, J.property, J.val.property.2.2⟩
      invFun := fun J => ⟨⟨J.val, J.property.1,
        J.property.2.1.trans (L.val.isLagrangian.1.trans (sympOrth_antitone L.property)),
        J.property.2.2⟩, J.property.2.1⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }).trans hC

open scoped Classical in
private lemma card_isotropic_step_above {n m : ℕ} {I : Submodule (ZMod 2) (PauliVec n)}
    (hI : IsIsotropic I) (hdim : Module.finrank (ZMod 2) I + (m + 1) = n) :
    Nat.card { J : Submodule (ZMod 2) (PauliVec n) //
      I ≤ J ∧ J ≤ sympOrth I ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 } =
      (2 ^ (m + 1) - 1) * (2 ^ (m + 1) + 1) := by
  have h1 := card_submodules_step hI
  have hdimOrth := finrank_sympOrth_add_finrank I
  have hexp : Module.finrank (ZMod 2) (sympOrth I) - Module.finrank (ZMod 2) I = 2 * (m + 1) := by
    omega
  rw [h1, hexp, two_mul, pow_add]
  have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
  zify [hpos, show 1 ≤ 2 ^ (m + 1) * 2 ^ (m + 1) by nlinarith]
  ring

open scoped Classical in
private lemma card_lagrangian_containing_aux {n : ℕ} :
    ∀ d : ℕ, ∀ (I : Submodule (ZMod 2) (PauliVec n)),
      IsIsotropic I → Module.finrank (ZMod 2) I + d = n →
      Nat.card { L : LagrangianSubspace n // I ≤ L.carrier } = lagrangianCount d := by
  intro d
  induction d with
  | zero =>
    intro I hI hdim
    have : Unique { L : LagrangianSubspace n // I ≤ L.carrier } :=
      { default := ⟨⟨I, ⟨hI, by omega⟩⟩, le_refl I⟩
        uniq := fun ⟨L, hIL⟩ => Subtype.ext <| LagrangianSubspace.ext <|
          (Submodule.eq_of_le_of_finrank_eq hIL (by rw [L.isLagrangian.2]; omega)).symm }
    rw [Nat.card_unique, lagrangianCount, Finset.range_zero, Finset.prod_empty]
  | succ m ih =>
    intro I hI hdim
    let A := { J : Submodule (ZMod 2) (PauliVec n) //
      I ≤ J ∧ J ≤ sympOrth I ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 }
    let B := { L : LagrangianSubspace n // I ≤ L.carrier }
    let _ : Fintype A := Fintype.ofFinite _
    let _ : Fintype B := Fintype.ofFinite _
    let r : A → B → Prop := fun J L => J.val ≤ L.val.carrier
    have hcount := Finset.card_mul_eq_card_mul r (s := Finset.univ) (t := Finset.univ)
      (m := lagrangianCount m) (n := 2 ^ (m + 1) - 1)
      (fun J _ => by
        have hih := ih J.val
          (isIsotropic_of_le_sympOrth_of_finrank_succ hI J.property.1 J.property.2.1 J.property.2.2)
          (by rw [J.property.2.2]; omega)
        rw [Finset.bipartiteAbove, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← hih]
        exact Nat.card_congr
          { toFun := fun L => ⟨L.val.val, L.property⟩
            invFun := fun L => ⟨⟨L.val, J.property.1.trans L.property⟩, L.property⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl })
      (fun L _ => by
        rw [Finset.bipartiteBelow, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact card_lagrangian_step_in_lagrangian hdim L)
    have hA : Fintype.card A = (2 ^ (m + 1) - 1) * (2 ^ (m + 1) + 1) :=
      (Nat.card_eq_fintype_card (α := A)).symm.trans (card_isotropic_step_above hI hdim)
    have hpos : 0 < 2 ^ (m + 1) - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero m) (by omega))
    simp only [Finset.card_univ, hA] at hcount
    rw [Nat.card_eq_fintype_card]
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [← hcount, lagrangianCount_succ]; ring)

/-- **Lagrangian Subspace Counting Above an Isotropic Subspace:** every `k`-dimensional isotropic
subspace `I ≤ PauliVec n` is contained in exactly `∏_{j=0}^{n-k-1} (2^{j+1} + 1)` Lagrangian
subspaces of `PauliVec n`. -/
theorem card_lagrangian_containing {n : ℕ} (I : Submodule (ZMod 2) (PauliVec n))
    (hI : IsIsotropic I) :
    Nat.card { L : LagrangianSubspace n // I ≤ L.carrier } =
      lagrangianCount (n - Module.finrank (ZMod 2) I) :=
  card_lagrangian_containing_aux (n - Module.finrank (ZMod 2) I) I hI
    (Nat.add_sub_of_le (isotropic_finrank_le I hI))

/-- Total number of Lagrangian subspaces of `PauliVec n` equals `∏_{j=0}^{n-1} (2^{j+1} + 1)`. -/
theorem card_lagrangianSubspace (n : ℕ) :
    Fintype.card (LagrangianSubspace n) = lagrangianCount n := by
  have h := card_lagrangian_containing (⊥ : Submodule (ZMod 2) (PauliVec n)) bot_le
  rw [finrank_bot, Nat.sub_zero, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => bot_le),
    Nat.card_eq_fintype_card] at h
  exact h

private lemma isIsotropic_span_pair {n : ℕ} {a b : PauliVec n} (hcomm : pauliSymp a b = 0) :
    IsIsotropic (Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))) := by
  rw [isIsotropic_iff]
  intro p hp q hq
  rw [Submodule.mem_span_pair] at hp hq
  rcases hp with ⟨ca, cb, rfl⟩
  rcases hq with ⟨da, db, rfl⟩
  rw [pauliSymp_add_left, pauliSymp_add_right, pauliSymp_add_right,
    pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_smul_left, pauliSymp_smul_right,
    pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_smul_left, pauliSymp_smul_right,
    pauliSymp_self, pauliSymp_self, hcomm, pauliSymp_comm b a, hcomm]
  ring

open scoped Classical in
private lemma card_lagrangian_containing_pair {n : ℕ} (a b : PauliVec n)
    (hcomm : pauliSymp a b = 0) :
    (Finset.univ.filter fun L : LagrangianSubspace n => a ∈ L.carrier ∧ b ∈ L.carrier).card =
      lagrangianCount (n - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set _))) := by
  let I : Submodule (ZMod 2) (PauliVec n) := Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))
  have hcard := card_lagrangian_containing I (isIsotropic_span_pair hcomm)
  let _ : Fintype { L : LagrangianSubspace n // I ≤ L.carrier } := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  rw [← hcard]
  congr 1
  ext L
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, Submodule.span_le,
    Set.pair_subset_iff, SetLike.mem_coe]

private lemma finrank_span_pair_cases {n : ℕ} (a b : PauliVec n) :
    (a = 0 ∧ b = 0 →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))) = 0) ∧
    ((a ≠ 0 ∧ b = 0 ∨ a = 0 ∧ b ≠ 0 ∨ a ≠ 0 ∧ b = a) →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))) = 1) ∧
    (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))) = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    rw [Set.pair_eq_singleton, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
  · rintro (⟨ha, rfl⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩)
    · rw [Set.pair_comm, Submodule.span_insert_zero, finrank_span_singleton ha]
    · rw [Submodule.span_insert_zero, finrank_span_singleton hb]
    · rw [Set.pair_eq_singleton, finrank_span_singleton ha]
  · rintro ⟨ha, hb, hab⟩
    have hnotmem : b ∉ Submodule.span (ZMod 2) ({a} : Set (PauliVec n)) := by
      intro hmem
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      rcases ZMod.eq_zero_or_one c with rfl | rfl
      · exact hb (by simpa only [zero_smul] using hc.symm)
      · exact hab (by simpa only [one_smul] using hc)
    rw [Set.pair_comm, Submodule.span_insert, sup_comm,
      Submodule.finrank_sup_span_singleton hnotmem, finrank_span_singleton ha]

/-! ### Section 2: Compatible sign maps and character orthogonality -/

/-- Compatible sign assignment `χ : S → Bool` (`(-1)^{χ(p)}`) on a subspace `S ≤ PauliVec n`,
satisfying `(-1)^{χ(p)} (-1)^{χ(q)} = pauliMulPhase p q * (-1)^{χ(p + q)}` for all `p, q ∈ S`. -/
@[ext]
structure CompatibleSign {n : ℕ} (S : Submodule (ZMod 2) (PauliVec n)) where
  /-- Sign bit `χ(p)` representing eigenvalue `(-1)^{χ(p)}` of `hermPauliOp p`. -/
  bit : S → Bool
  /-- Compatibility with Hermitian Pauli multiplication on `S`. -/
  mul_compat : ∀ p q : S,
    (signVal (bit p) : ℂ) * (signVal (bit q) : ℂ) =
      pauliMulPhase p.val q.val * (signVal (bit (p + q)) : ℂ)

/-- `CompatibleSign S` is finite for every subspace `S ≤ PauliVec n`. -/
noncomputable instance instFintypeCompatibleSign {n : ℕ} (S : Submodule (ZMod 2) (PauliVec n)) :
    Fintype (CompatibleSign S) :=
  have : Finite (CompatibleSign S) :=
    Finite.of_injective CompatibleSign.bit fun _ _ h => CompatibleSign.ext h
  Fintype.ofFinite _

/-- Every compatible sign map sends `0` to `false` (eigenvalue `+1`). -/
@[simp] theorem CompatibleSign.bit_zero {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (χ : CompatibleSign S) : χ.bit 0 = false := by
  have h := χ.mul_compat 0 0
  rw [ZeroMemClass.coe_zero, pauliMulPhase_zero_left, one_mul, add_zero] at h
  have hsq : (signVal (χ.bit 0) : ℂ) * (signVal (χ.bit 0) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (χ.bit 0)
  rw [hsq] at h
  cases hb : χ.bit 0
  · rfl
  · rw [hb, signVal_true, Complex.ofReal_neg, Complex.ofReal_one] at h
    exact absurd h (by norm_num)

private def orderedVecSum {n k : ℕ} (g : Fin k → PauliVec n)
    (a : Fin k → Bool) : List (Fin k) → PauliVec n
  | [] => 0
  | i :: is => (if a i then g i else 0) + orderedVecSum g a is

private lemma pauliListProd_eq_sign_smul {n k : ℕ} {g : Fin k → PauliVec n}
    (hcomm : ∀ i j, pauliSymp (g i) (g j) = 0) (a : Fin k → Bool) (l : List (Fin k)) :
    ∃ s : Bool, pauliListProd (fun i => hermPauliOp (g i)) a l =
      (signVal s : ℂ) • hermPauliOp (orderedVecSum g a l) := by
  have horth : ∀ i, ∀ l' : List (Fin k), pauliSymp (g i) (orderedVecSum g a l') = 0 := by
    intro i l'
    induction l' with
    | nil => exact pauliSymp_zero_right (g i)
    | cons j js ih =>
      simp only [orderedVecSum, pauliSymp_add_right, ih, add_zero]
      cases a j
      · simp only [Bool.false_eq_true, ↓reduceIte, pauliSymp_zero_right]
      · simp only [↓reduceIte]; exact hcomm i j
  induction l with
  | nil =>
    exact ⟨false, by
      simp only [pauliListProd, orderedVecSum, signVal_false, Complex.ofReal_one, one_smul,
        hermPauliOp_zero]⟩
  | cons i is ih =>
    rcases ih with ⟨s, hs⟩
    simp only [pauliListProd, orderedVecSum]
    cases a i
    · exact ⟨s, by simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, zero_add, hs]⟩
    · simp only [↓reduceIte]
      rw [hs, Matrix.mul_smul, hermPauliOp_mul, smul_smul]
      rcases pauliMulPhase_eq_one_or_neg_one (horth i is) with hβ | hβ
      · exact ⟨s, by rw [hβ, mul_one]⟩
      · exact ⟨!s, by rw [hβ, signVal_not, Complex.ofReal_neg, mul_neg, mul_one]⟩

private lemma orderedVecSum_finRange {n k : ℕ} (g : Fin k → PauliVec n) (v : Fin k → ZMod 2) :
    orderedVecSum g (fun i => decide (v i = 1)) (List.finRange k) = ∑ i : Fin k, v i • g i := by
  have haux : ∀ l : List (Fin k),
      orderedVecSum g (fun i => decide (v i = 1)) l = (l.map fun i => v i • g i).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [orderedVecSum, List.map_cons, List.sum_cons, ih]
      congr 1
      rcases ZMod.eq_zero_or_one (v i) with h | h
      · simp only [h, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, zero_smul]
      · simp only [h, decide_true, ↓reduceIte, one_smul]
  rw [haux, Fin.sum_univ_def]

/-- Every isotropic subspace `S ≤ PauliVec n` admits at least one compatible sign assignment. -/
theorem exists_compatibleSign {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (hS : IsIsotropic S) : Nonempty (CompatibleSign S) := by
  let k := Module.finrank (ZMod 2) S
  let b : Module.Basis (Fin k) (ZMod 2) S := Module.finBasis (ZMod 2) S
  let g : Fin k → PauliVec n := fun i => (b i).val
  let mask : S → Fin k → Bool := fun p i => decide (b.repr p i = 1)
  have hcomm : ∀ i j, pauliSymp (g i) (g j) = 0 :=
    fun i j => hS (b i).property (b j).val (b j).property
  have hgcomm : ∀ i j, hermPauliOp (g i) * hermPauliOp (g j) =
      hermPauliOp (g j) * hermPauliOp (g i) := fun i j => by
    rw [hermPauliOp_mul_comm_iff, hcomm i j, ite_eq_left rfl, one_smul]
  have hsum : ∀ p : S, orderedVecSum g (mask p) (List.finRange k) = p.val := fun p => by
    rw [orderedVecSum_finRange]
    simpa only [Submodule.coe_sum, SetLike.val_smul, g] using congrArg Subtype.val (b.sum_repr p)
  let s : S → Bool := fun p =>
    Classical.choose (pauliListProd_eq_sign_smul hcomm (mask p) (List.finRange k))
  have hs : ∀ p : S, pauliListProd (fun i => hermPauliOp (g i)) (mask p) (List.finRange k) =
      (signVal (s p) : ℂ) • hermPauliOp p.val := fun p => by
    have h : pauliListProd (fun i => hermPauliOp (g i)) (mask p) (List.finRange k) =
        (signVal (s p) : ℂ) • hermPauliOp (orderedVecSum g (mask p) (List.finRange k)) :=
      Classical.choose_spec (pauliListProd_eq_sign_smul hcomm (mask p) (List.finRange k))
    rwa [hsum p] at h
  refine ⟨⟨s, fun p q => ?_⟩⟩
  have hprod := pauliListProd_mul (mask p) (mask q) (List.finRange k)
    (fun i _ j _ => hgcomm i j) (fun i _ => hermPauliOp_mul_self (g i))
  have hmask : (fun i => xor (mask p i) (mask q i)) = mask (p + q) := funext fun i => by
    simp only [mask, map_add, add_apply]
    rcases ZMod.eq_zero_or_one (b.repr p i) with hp | hp <;>
      rcases ZMod.eq_zero_or_one (b.repr q i) with hq | hq <;> rw [hp, hq] <;> decide
  rw [hmask, hs p, hs q, hs (p + q), Matrix.smul_mul, Matrix.mul_smul, hermPauliOp_mul,
    smul_smul, smul_smul] at hprod
  have hsc := smul_hermPauliOp_inj hprod
  have hβ2 := pauliMulPhase_mul_self (hS p.property q.val q.property)
  linear_combination (signVal (s p) : ℂ) * (signVal (s q) : ℂ) * (-hβ2) +
    pauliMulPhase p.val q.val * hsc

private def CompatibleSign.twist {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (φ : Module.Dual (ZMod 2) S) (χ : CompatibleSign S) : CompatibleSign S where
  bit p := xor (decide (φ p ≠ 0)) (χ.bit p)
  mul_compat p q := by
    have hadd : decide (φ (p + q) ≠ 0) = xor (decide (φ p ≠ 0)) (decide (φ q ≠ 0)) := by
      rw [map_add]
      rcases ZMod.eq_zero_or_one (φ p) with ha | ha <;>
        rcases ZMod.eq_zero_or_one (φ q) with hb | hb <;>
        rw [ha, hb] <;> decide
    have hmul := χ.mul_compat p q
    push_cast [signVal_xor, hadd]
    linear_combination (signVal (decide (φ p ≠ 0)) : ℂ) * (signVal (decide (φ q ≠ 0)) : ℂ) * hmul

private lemma compatibleSign_ratio_add {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (χ χ₀ : CompatibleSign S) (p q : S) :
    (if xor (χ.bit (p + q)) (χ₀.bit (p + q)) then (1 : ZMod 2) else 0) =
      (if xor (χ.bit p) (χ₀.bit p) then 1 else 0) +
        (if xor (χ.bit q) (χ₀.bit q) then 1 else 0) := by
  have hsq (b : Bool) : (signVal b : ℂ) * signVal b = 1 := by exact_mod_cast signVal_mul_self b
  have heq : (signVal (xor (xor (χ.bit p) (χ₀.bit p)) (xor (χ.bit q) (χ₀.bit q))) : ℂ) =
      signVal (xor (χ.bit (p + q)) (χ₀.bit (p + q))) := by
    push_cast [signVal_xor]
    linear_combination
      (signVal (χ₀.bit p) : ℂ) * signVal (χ₀.bit q) * signVal (χ₀.bit (p + q)) *
        ((signVal (χ₀.bit (p + q)) : ℂ) * χ.mul_compat p q -
         (signVal (χ.bit (p + q)) : ℂ) * χ₀.mul_compat p q) -
      (signVal (χ.bit p) : ℂ) * signVal (χ.bit q) * signVal (χ₀.bit p) * signVal (χ₀.bit q) *
        hsq (χ₀.bit (p + q)) +
      (signVal (χ.bit (p + q)) : ℂ) * signVal (χ₀.bit (p + q)) *
        ((signVal (χ₀.bit p) : ℂ) ^ 2 * hsq (χ₀.bit q) + hsq (χ₀.bit p))
  have hbool : xor (χ.bit (p + q)) (χ₀.bit (p + q)) =
      xor (xor (χ.bit p) (χ₀.bit p)) (xor (χ.bit q) (χ₀.bit q)) := by
    cases ha : xor (xor (χ.bit p) (χ₀.bit p)) (xor (χ.bit q) (χ₀.bit q)) <;>
      cases hb : xor (χ.bit (p + q)) (χ₀.bit (p + q)) <;>
      simp only [ha, hb, signVal_false, signVal_true, Complex.ofReal_one,
        Complex.ofReal_neg] at heq <;> first | rfl | norm_num at heq
  rw [hbool]
  cases xor (χ.bit p) (χ₀.bit p) <;> cases xor (χ.bit q) (χ₀.bit q) <;> decide

private noncomputable def dual_equiv_compatibleSign {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (χ₀ : CompatibleSign S) :
    Module.Dual (ZMod 2) S ≃ CompatibleSign S where
  toFun φ := χ₀.twist φ
  invFun χ :=
    { toFun := fun p => if xor (χ.bit p) (χ₀.bit p) then 1 else 0
      map_add' := compatibleSign_ratio_add χ χ₀
      map_smul' := fun c p => by
        rcases ZMod.eq_zero_or_one c with rfl | rfl
        · simp only [zero_smul, CompatibleSign.bit_zero, Bool.xor_self, Bool.false_eq_true,
            ↓reduceIte, RingHom.id_apply, smul_eq_mul, zero_mul]
        · simp only [one_smul, RingHom.id_apply, smul_eq_mul, one_mul] }
  left_inv φ := by
    apply LinearMap.ext; intro p
    change (if xor (xor (decide (φ p ≠ 0)) (χ₀.bit p)) (χ₀.bit p) then (1 : ZMod 2) else 0) = φ p
    rcases ZMod.eq_zero_or_one (φ p) with ha | ha <;> rw [ha] <;> cases χ₀.bit p <;> decide
  right_inv χ := by
    apply CompatibleSign.ext; funext p
    change xor (decide ((if xor (χ.bit p) (χ₀.bit p) then (1 : ZMod 2) else 0) ≠ 0))
      (χ₀.bit p) = χ.bit p
    cases χ.bit p <;> cases χ₀.bit p <;> decide

/-- Every isotropic subspace `S ≤ PauliVec n` has exactly `2^(finrank S)` compatible sign maps. -/
theorem card_compatibleSign {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)} (hS : IsIsotropic S) :
    Fintype.card (CompatibleSign S) = 2 ^ Module.finrank (ZMod 2) S := by
  obtain ⟨χ₀⟩ := exists_compatibleSign hS
  have : Finite (Module.Dual (ZMod 2) S) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (Module.Dual (ZMod 2) S) := Fintype.ofFinite _
  rw [← Fintype.card_congr (dual_equiv_compatibleSign χ₀),
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Subspace.dual_finrank_eq]

/-- **Character Orthogonality on Compatible Signs:** averaging `(-1)^{χ(p)}` over all compatible
sign maps on an isotropic subspace `S` gives `2^(dim S)` for `p = 0` and `0` for `p ≠ 0`. -/
theorem sum_compatibleSign_single {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (hS : IsIsotropic S) (p : S) :
    (∑ χ : CompatibleSign S, (signVal (χ.bit p) : ℂ)) =
      if p = 0 then (2 ^ Module.finrank (ZMod 2) S : ℂ) else 0 := by
  obtain ⟨χ₀⟩ := exists_compatibleSign hS
  by_cases hp : p = 0
  · subst hp
    simp only [CompatibleSign.bit_zero, signVal_false, Complex.ofReal_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, card_compatibleSign hS, ↓reduceIte, Nat.cast_pow,
      Nat.cast_ofNat]
  · rw [ite_eq_right hp]
    let b : Module.Basis (Fin (Module.finrank (ZMod 2) S)) (ZMod 2) S := Module.finBasis (ZMod 2) S
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, b.repr p i₀ ≠ 0 :=
      Finsupp.ne_iff.mp fun h => hp (b.repr.injective (h.trans (map_zero b.repr).symm))
    have hi₀ : b.repr p i₀ = 1 := ZMod.eq_one_of_ne_zero hi₀
    let φ₁ : Module.Dual (ZMod 2) S := b.coord i₀
    let e : CompatibleSign S ≃ CompatibleSign S :=
      (dual_equiv_compatibleSign χ₀).symm.trans
        ((Equiv.addLeft φ₁).trans (dual_equiv_compatibleSign χ₀))
    have hflip : ∀ χ : CompatibleSign S,
        (signVal ((e χ).bit p) : ℂ) = -(signVal (χ.bit p) : ℂ) := by
      intro χ
      obtain ⟨φ, rfl⟩ := (dual_equiv_compatibleSign χ₀).surjective χ
      have he : e (dual_equiv_compatibleSign χ₀ φ) = dual_equiv_compatibleSign χ₀ (φ₁ + φ) := by
        simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
      rw [he]
      change (signVal (xor (decide ((φ₁ + φ) p ≠ 0)) (χ₀.bit p)) : ℂ) =
        -(signVal (xor (decide (φ p ≠ 0)) (χ₀.bit p)) : ℂ)
      rw [LinearMap.add_apply]
      have hφ₁ : φ₁ p = 1 := hi₀
      rw [hφ₁]
      rcases ZMod.eq_zero_or_one (φ p) with ha | ha <;> rw [ha]
      · cases χ₀.bit p <;> norm_num
      · rw [show (1 : ZMod 2) + 1 = 0 by decide]; cases χ₀.bit p <;> norm_num
    have hneg : (∑ χ : CompatibleSign S, (signVal (χ.bit p) : ℂ)) =
        -(∑ χ : CompatibleSign S, (signVal (χ.bit p) : ℂ)) := by
      calc (∑ χ : CompatibleSign S, (signVal (χ.bit p) : ℂ))
          = ∑ χ : CompatibleSign S, (signVal ((e χ).bit p) : ℂ) :=
              (Fintype.sum_equiv e _ _ fun _ => rfl).symm
        _ = ∑ χ : CompatibleSign S, -(signVal (χ.bit p) : ℂ) :=
              Finset.sum_congr rfl fun χ _ => hflip χ
        _ = -(∑ χ : CompatibleSign S, (signVal (χ.bit p) : ℂ)) := by rw [Finset.sum_neg_distrib]
    exact (mul_eq_zero.mp (by linear_combination hneg :
      (2 : ℂ) * (∑ χ : CompatibleSign S, (signVal (χ.bit p) : ℂ)) = 0)).resolve_left (by norm_num)

/-- **Third-Order Character Orthogonality on Compatible Signs:** summing
`(-1)^{χ(a) + χ(b) + χ(c)}` over all `χ : CompatibleSign S` keeps only `c = a + b`, with exact
weight `2^(dim S) * pauliMulPhase a b`. -/
theorem sum_compatibleSign_triple {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (hS : IsIsotropic S) (a b c : S) :
    (∑ χ : CompatibleSign S,
        (signVal (χ.bit a) : ℂ) * (signVal (χ.bit b) : ℂ) * (signVal (χ.bit c) : ℂ)) =
      if c = a + b then (2 ^ Module.finrank (ZMod 2) S : ℂ) * pauliMulPhase a.val b.val else 0 := by
  have hterm : ∀ χ : CompatibleSign S,
      (signVal (χ.bit a) : ℂ) * (signVal (χ.bit b) : ℂ) * (signVal (χ.bit c) : ℂ) =
        (pauliMulPhase a.val b.val * pauliMulPhase (a + b).val c.val) *
          (signVal (χ.bit (a + b + c)) : ℂ) := fun χ => by
    rw [χ.mul_compat a b, mul_assoc, χ.mul_compat (a + b) c]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_compatibleSign_single hS (a + b + c)]
  have hiff : a + b + c = 0 ↔ c = a + b := by
    constructor <;> intro h
    · apply Subtype.ext
      have := congrArg (· + (a + b).val) (congrArg Subtype.val h)
      change (a + b).val + c.val + (a + b).val = 0 + (a + b).val at this
      rwa [zero_add, add_comm (a + b).val c.val, pauliVec_add_cancel_right] at this
    · subst h; exact Subtype.ext (pauliVec_add_self (a + b).val)
  by_cases hcab : c = a + b
  · rw [ite_eq_left hcab, ite_eq_left (hiff.mpr hcab), hcab, pauliMulPhase_self, mul_one, mul_comm]
  · rw [ite_eq_right hcab, ite_eq_right (mt hiff.mp hcab), mul_zero]

/-- Label indexing all `n`-qubit stabilizer states up to global phase: a Lagrangian subspace
together with a compatible sign assignment. -/
@[ext]
structure UnitStabilizerLabel (n : ℕ) where
  /-- The Lagrangian stabilizer subspace `S ≤ PauliVec n`. -/
  lagrangian : LagrangianSubspace n
  /-- The compatible sign assignment on `lagrangian.carrier`. -/
  sign : CompatibleSign lagrangian.carrier

private def unitStabilizerLabelEquivSigma (n : ℕ) :
    UnitStabilizerLabel n ≃ Σ L : LagrangianSubspace n, CompatibleSign L.carrier where
  toFun s := ⟨s.lagrangian, s.sign⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `UnitStabilizerLabel n` is finite for every `n : ℕ`. -/
noncomputable instance instFintypeUnitStabilizerLabel (n : ℕ) :
    Fintype (UnitStabilizerLabel n) :=
  Fintype.ofEquiv (Σ L : LagrangianSubspace n, CompatibleSign L.carrier)
    ⟨fun p => ⟨p.1, p.2⟩, fun s => ⟨s.lagrangian, s.sign⟩, fun _ => rfl, fun _ => rfl⟩

/-- **Exact Stabilizer State Count** ([KuengGross2015], arXiv:1510.02767v1, Proposition 2,
Eq. (25), p. 9, for `d = 2`): there are `2^n ∏_{j=0}^{n-1} (2^{j+1} + 1)` stabilizer labels
(and, by `pureState_stabilizerVec_injective`, this many distinct `n`-qubit stabilizer states up to
global phase; `1, 6, 60, 1080, ...` for `n = 0, 1, 2, 3, ...`). -/
theorem stabilizerStates_card (n : ℕ) :
    Fintype.card (UnitStabilizerLabel n) = 2 ^ n * ∏ j ∈ Finset.range n, (2 ^ (j + 1) + 1) := by
  rw [Fintype.card_congr (unitStabilizerLabelEquivSigma n), Fintype.card_sigma]
  have hterm : ∀ L : LagrangianSubspace n, Fintype.card (CompatibleSign L.carrier) = 2 ^ n :=
    fun L => by rw [card_compatibleSign L.isLagrangian.1, L.isLagrangian.2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_lagrangianSubspace,
    lagrangianCount, mul_comm]

/-- `UnitStabilizerLabel n` has strictly positive cardinality for all `n : ℕ`. -/
theorem stabilizerStates_card_pos (n : ℕ) : 0 < Fintype.card (UnitStabilizerLabel n) := by
  rw [stabilizerStates_card]
  exact Nat.mul_pos (by positivity) (lagrangianCount_pos n)

/-! ### Section 3: Stabilizer projectors and unit state vector extraction -/

/-- Signed indicator `(-1)^{χ(p)}` if `p ∈ L.lagrangian.carrier`, else `0`. -/
@[expose] noncomputable def stabilizerCoeff {n : ℕ} (L : UnitStabilizerLabel n)
    (p : PauliVec n) : ℂ :=
  @dite _ (p ∈ L.lagrangian.carrier) (Classical.dec _)
    (fun hp => (signVal (L.sign.bit ⟨p, hp⟩) : ℂ))
    (fun _ => 0)

/-- Value of `stabilizerCoeff L p` when `p ∈ L.lagrangian.carrier`. -/
theorem stabilizerCoeff_of_mem {n : ℕ} (L : UnitStabilizerLabel n) {p : PauliVec n}
    (hp : p ∈ L.lagrangian.carrier) :
    stabilizerCoeff L p = (signVal (L.sign.bit ⟨p, hp⟩) : ℂ) :=
  dite_eq_left hp

/-- Value of `stabilizerCoeff L p` when `p ∉ L.lagrangian.carrier`. -/
theorem stabilizerCoeff_of_notMem {n : ℕ} (L : UnitStabilizerLabel n) {p : PauliVec n}
    (hp : p ∉ L.lagrangian.carrier) :
    stabilizerCoeff L p = 0 :=
  dite_eq_right hp

/-- The rank-1 stabilizer projector `P_L = 2^{-n} ∑_{p ∈ S} (-1)^{χ(p)} hermPauliOp p`. -/
@[expose] noncomputable def stabilizerProjector {n : ℕ} (L : UnitStabilizerLabel n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliVec n, stabilizerCoeff L p • hermPauliOp p

/-- Pauli trace projection: `Tr(P_L * hermPauliOp q) = stabilizerCoeff L q`. -/
theorem trace_stabilizerProjector_mul_hermPauliOp {n : ℕ} (L : UnitStabilizerLabel n)
    (q : PauliVec n) : (stabilizerProjector L * hermPauliOp q).trace = stabilizerCoeff L q := by
  rw [stabilizerProjector, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
    smul_eq_mul]
  have hsum : (∑ p : PauliVec n, (stabilizerCoeff L p • hermPauliOp p * hermPauliOp q).trace) =
      stabilizerCoeff L q * (2 ^ n : ℂ) := by
    rw [Finset.sum_eq_single q]
    · rw [Matrix.smul_mul, hermPauliOp_mul_self, Matrix.trace_smul, smul_eq_mul,
        ← hermPauliOp_zero, trace_hermPauliOp, ite_eq_left rfl]
    · intro p _ hpq
      have hne : p + q ≠ 0 := fun h0 => hpq <| by
        have := congrArg (· + q) h0
        rwa [add_assoc, pauliVec_add_self, add_zero, zero_add] at this
      rw [Matrix.smul_mul, hermPauliOp_mul, smul_smul, Matrix.trace_smul, trace_hermPauliOp,
        ite_eq_right hne, smul_zero]
    · intro hm; exact absurd (Finset.mem_univ q) hm
  rw [hsum, ← mul_assoc, mul_comm ((2 ^ n : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ (by positivity),
    mul_one]

/-- Distinct stabilizer labels yield distinct rank-1 stabilizer projectors
([KuengGross2015], arXiv:1510.02767v1, Theorem 3, pp. 5–6). -/
theorem stabilizerProjector_injective {n : ℕ} :
    Function.Injective (@stabilizerProjector n) := by
  intro L₁ L₂ hP
  have hcoeff (q : PauliVec n) : stabilizerCoeff L₁ q = stabilizerCoeff L₂ q := by
    rw [← trace_stabilizerProjector_mul_hermPauliOp L₁ q, hP,
      trace_stabilizerProjector_mul_hermPauliOp L₂ q]
  have hsign_ne (b : Bool) : (signVal b : ℂ) ≠ 0 := by cases b <;> norm_num
  have hcarr : L₁.lagrangian.carrier = L₂.lagrangian.carrier := by
    ext q
    constructor <;> intro hq
    · by_contra hq2
      have h := hcoeff q
      rw [stabilizerCoeff_of_mem L₁ hq, stabilizerCoeff_of_notMem L₂ hq2] at h
      exact hsign_ne _ h
    · by_contra hq1
      have h := hcoeff q
      rw [stabilizerCoeff_of_notMem L₁ hq1, stabilizerCoeff_of_mem L₂ hq] at h
      exact hsign_ne _ h.symm
  cases L₁ with | mk S₁ χ₁ =>
  cases L₂ with | mk S₂ χ₂ =>
  have hS : S₁ = S₂ := LagrangianSubspace.ext hcarr
  subst hS
  congr 1
  ext ⟨q, hq⟩
  have h := hcoeff q
  rw [stabilizerCoeff_of_mem ⟨S₁, χ₁⟩ hq, stabilizerCoeff_of_mem ⟨S₁, χ₂⟩ hq] at h
  cases h1 : χ₁.bit ⟨q, hq⟩ <;> cases h2 : χ₂.bit ⟨q, hq⟩
  · rfl
  · rw [h1, h2, signVal_false, signVal_true] at h; norm_num at h
  · rw [h1, h2, signVal_false, signVal_true] at h; norm_num at h
  · rfl

/-- Every `stabilizerProjector L` is Hermitian. -/
theorem stabilizerProjector_isHermitian {n : ℕ} (L : UnitStabilizerLabel n) :
    (stabilizerProjector L).IsHermitian := by
  rw [Matrix.IsHermitian, stabilizerProjector, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum]
  have h2 : star ((2 ^ n : ℂ)⁻¹) = (2 ^ n : ℂ)⁻¹ := by
    rw [star_inv₀, star_pow, Complex.star_def, map_ofNat]
  rw [h2]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_smul, (hermPauliOp_isHermitian p).eq]
  congr 1
  by_cases hp : p ∈ L.lagrangian.carrier
  · rw [stabilizerCoeff_of_mem L hp, Complex.star_def, Complex.conj_ofReal]
  · rw [stabilizerCoeff_of_notMem L hp, star_zero]

/-- Every `stabilizerProjector L` has trace `1`. -/
theorem trace_stabilizerProjector {n : ℕ} (L : UnitStabilizerLabel n) :
    (stabilizerProjector L).trace = 1 := by
  have h := trace_stabilizerProjector_mul_hermPauliOp L 0
  rw [hermPauliOp_zero, Matrix.mul_one, stabilizerCoeff_of_mem L L.lagrangian.carrier.zero_mem] at h
  simpa only [show (⟨0, L.lagrangian.carrier.zero_mem⟩ : L.lagrangian.carrier) = 0 from rfl,
    CompatibleSign.bit_zero, signVal_false, Complex.ofReal_one] using h

open scoped Classical in
private lemma stabilizerCoeff_mul_phase {n : ℕ} (L : UnitStabilizerLabel n) (p q : PauliVec n) :
    stabilizerCoeff L p * (stabilizerCoeff L q * pauliMulPhase p q) =
      if p ∈ L.lagrangian.carrier then stabilizerCoeff L (p + q) else 0 := by
  by_cases hp : p ∈ L.lagrangian.carrier
  · rw [ite_eq_left hp]
    by_cases hq : q ∈ L.lagrangian.carrier
    · have hpq : p + q ∈ L.lagrangian.carrier := L.lagrangian.carrier.add_mem hp hq
      rw [stabilizerCoeff_of_mem L hp, stabilizerCoeff_of_mem L hq, stabilizerCoeff_of_mem L hpq]
      have hc := L.sign.mul_compat ⟨p, hp⟩ ⟨q, hq⟩
      have hβ2 := pauliMulPhase_mul_self (L.lagrangian.isLagrangian.1 hp q hq)
      linear_combination pauliMulPhase p q * hc +
        (signVal (L.sign.bit ⟨p + q, hpq⟩) : ℂ) * hβ2
    · have hpq : p + q ∉ L.lagrangian.carrier := fun h => hq (by
        have := L.lagrangian.carrier.add_mem hp h
        rwa [← add_assoc, pauliVec_add_self, zero_add] at this)
      rw [stabilizerCoeff_of_notMem L hq, stabilizerCoeff_of_notMem L hpq, zero_mul, mul_zero]
  · rw [ite_eq_right hp, stabilizerCoeff_of_notMem L hp, zero_mul]

/-- Eigen-equation on the stabilizer projector:
`hermPauliOp p * P_L = (-1)^{χ(p)} • P_L` for all `p ∈ L.lagrangian.carrier`
([KuengGross2015], arXiv:1510.02767v1, Theorem 3, p. 5). -/
theorem hermPauliOp_mul_stabilizerProjector {n : ℕ} (L : UnitStabilizerLabel n)
    {p : PauliVec n} (hp : p ∈ L.lagrangian.carrier) :
    hermPauliOp p * stabilizerProjector L =
      (signVal (L.sign.bit ⟨p, hp⟩) : ℂ) • stabilizerProjector L := by
  have hsq : (signVal (L.sign.bit ⟨p, hp⟩) : ℂ) * (signVal (L.sign.bit ⟨p, hp⟩) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (L.sign.bit ⟨p, hp⟩)
  rw [stabilizerProjector, Matrix.mul_smul, Matrix.mul_sum, smul_smul, mul_comm, ← smul_smul]
  congr 1
  have hterm (q : PauliVec n) : hermPauliOp p * (stabilizerCoeff L q • hermPauliOp q) =
      ((signVal (L.sign.bit ⟨p, hp⟩) : ℂ) * stabilizerCoeff L (p + q)) • hermPauliOp (p + q) := by
    rw [Matrix.mul_smul, hermPauliOp_mul, smul_smul]
    congr 1
    have hmul := stabilizerCoeff_mul_phase L p q
    rw [ite_eq_left hp, stabilizerCoeff_of_mem L hp] at hmul
    linear_combination (signVal (L.sign.bit ⟨p, hp⟩) : ℂ) * hmul -
      (stabilizerCoeff L q * pauliMulPhase p q) * hsq
  simp_rw [hterm, ← smul_smul, ← Finset.smul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft p)
    (fun q => stabilizerCoeff L (p + q) • hermPauliOp (p + q))
    (fun q => stabilizerCoeff L q • hermPauliOp q) fun _ => rfl

open scoped Classical in
/-- Every `stabilizerProjector L` is idempotent: `P_L * P_L = P_L`. -/
theorem stabilizerProjector_mul_self {n : ℕ} (L : UnitStabilizerLabel n) :
    stabilizerProjector L * stabilizerProjector L = stabilizerProjector L := by
  have hcardS : ((Finset.univ.filter fun p : PauliVec n => p ∈ L.lagrangian.carrier).card : ℂ) =
      (2 ^ n : ℂ) := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      L.lagrangian.isLagrangian.2]
    push_cast; rfl
  nth_rw 1 [stabilizerProjector]
  rw [Matrix.smul_mul, Matrix.sum_mul]
  have hterm (p : PauliVec n) :
      (stabilizerCoeff L p • hermPauliOp p) * stabilizerProjector L =
        if p ∈ L.lagrangian.carrier then stabilizerProjector L else 0 := by
    by_cases hp : p ∈ L.lagrangian.carrier
    · rw [ite_eq_left hp, Matrix.smul_mul, hermPauliOp_mul_stabilizerProjector L hp, smul_smul,
        stabilizerCoeff_of_mem L hp, show (signVal (L.sign.bit ⟨p, hp⟩) : ℂ) *
          signVal (L.sign.bit ⟨p, hp⟩) = 1 by exact_mod_cast signVal_mul_self _, one_smul]
    · rw [ite_eq_right hp, stabilizerCoeff_of_notMem L hp, zero_smul, Matrix.zero_mul]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, hcardS, smul_smul,
    inv_mul_cancel₀ (by positivity : (2 ^ n : ℂ) ≠ 0), one_smul]

private lemma diag_re_eq_sum_norm_sq {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}
    (hH : P.IsHermitian) (hidem : P * P = P) (x : ι) :
    (P x x).re = ∑ y : ι, ‖P y x‖ ^ 2 := by
  have hxx : P x x = ∑ y : ι, (‖P y x‖ ^ 2 : ℂ) := by
    calc P x x = (P * P) x x := by rw [hidem]
      _ = ∑ y : ι, P x y * P y x := Matrix.mul_apply
      _ = ∑ y : ι, star (P y x) * P y x := Finset.sum_congr rfl fun y _ => by
            have := congrFun (congrFun hH.eq x) y
            rw [Matrix.conjTranspose_apply] at this; rw [← this]
      _ = ∑ y : ι, (‖P y x‖ ^ 2 : ℂ) := Finset.sum_congr rfl fun y _ => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; rfl
  rw [hxx, Complex.re_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem exists_stabilizerProjector_diag_pos {n : ℕ} (L : UnitStabilizerLabel n) :
    ∃ x : Fin n → Bool, 0 < (stabilizerProjector L x x).re := by
  have hsum : (∑ x : Fin n → Bool, (stabilizerProjector L x x).re) = 1 := by
    rw [← Complex.re_sum]
    have htr := congrArg Complex.re (trace_stabilizerProjector L)
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.one_re] using htr
  by_contra hall
  push Not at hall
  have hle : (∑ x : Fin n → Bool, (stabilizerProjector L x x).re) ≤ 0 :=
    Finset.sum_nonpos fun x _ => hall x
  linarith

/-- Unit stabilizer state vector `|ψ_L⟩ ∈ Qubits n` extracted from the rank-1 projector
`stabilizerProjector L` via a positive diagonal column. -/
noncomputable def stabilizerVec {n : ℕ} (L : UnitStabilizerLabel n) :
    EuclideanSpace ℂ (Fin n → Bool) :=
  let x₀ := Classical.choose (exists_stabilizerProjector_diag_pos L)
  WithLp.toLp 2 fun y =>
    stabilizerProjector L y x₀ / ((Real.sqrt (stabilizerProjector L x₀ x₀).re : ℝ) : ℂ)

/-- Every extracted stabilizer vector `stabilizerVec L` has unit Euclidean norm. -/
theorem norm_stabilizerVec {n : ℕ} (L : UnitStabilizerLabel n) :
    ‖stabilizerVec L‖ = 1 := by
  set x₀ := Classical.choose (exists_stabilizerProjector_diag_pos L)
  have hpos : 0 < (stabilizerProjector L x₀ x₀).re :=
    Classical.choose_spec (exists_stabilizerProjector_diag_pos L)
  have hsq : ‖stabilizerVec L‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ y : Fin n → Bool,
        ‖(stabilizerVec L).ofLp y‖ ^ 2 =
          ‖stabilizerProjector L y x₀‖ ^ 2 / (stabilizerProjector L x₀ x₀).re := fun y => by
      change ‖stabilizerProjector L y x₀ /
          ((Real.sqrt (stabilizerProjector L x₀ x₀).re : ℝ) : ℂ)‖ ^ 2 = _
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (le_of_lt hpos)]
    simp_rw [hterm, ← Finset.sum_div,
      ← diag_re_eq_sum_norm_sq (stabilizerProjector_isHermitian L)
        (stabilizerProjector_mul_self L) x₀]
    exact div_self (ne_of_gt hpos)
  nlinarith [norm_nonneg (stabilizerVec L)]

private lemma pureState_eq_of_rankOne_projector {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hidem : P * P = P) (htr : P.trace = 1)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (habs : P * pureState ψ = pureState ψ) :
    pureState ψ = P := by
  let Q : Matrix ι ι ℂ := P - pureState ψ
  have hψH : (pureState ψ).IsHermitian := (posSemidef_pureState ψ).isHermitian
  have hQH : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hH.eq, hψH.eq]
  have habsR : pureState ψ * P = pureState ψ := by
    have h := congrArg Matrix.conjTranspose habs
    rwa [Matrix.conjTranspose_mul, hH.eq, hψH.eq] at h
  have hQidem : Q * Q = Q := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hidem, habs, habsR,
      pureState_mul_self_of_norm_eq_one ψ hψ]
    abel
  have hQtr : Q.trace = 0 := by
    rw [Matrix.trace_sub, htr, (isDensityMatrix_pureState hψ).trace_eq_one, sub_self]
  have hsum0 : (∑ x : ι, ∑ y : ι, ‖Q y x‖ ^ 2) = 0 := by
    have hdiag := fun x => diag_re_eq_sum_norm_sq hQH hQidem x
    simp_rw [← hdiag, ← Complex.re_sum]
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.zero_re] using congrArg Complex.re hQtr
  have hQzero : Q = 0 := by
    ext y x
    have hx0 : (∑ y' : ι, ‖Q y' x‖ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsum0 x (Finset.mem_univ x)
    have hy0 : ‖Q y x‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hx0 y (Finset.mem_univ y)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)
  exact (sub_eq_zero.mp hQzero).symm

/-- The outer product `pureState (stabilizerVec L)` equals `stabilizerProjector L`. -/
theorem pureState_stabilizerVec {n : ℕ} (L : UnitStabilizerLabel n) :
    pureState (stabilizerVec L) = stabilizerProjector L := by
  set x₀ := Classical.choose (exists_stabilizerProjector_diag_pos L)
  refine pureState_eq_of_rankOne_projector (stabilizerProjector_isHermitian L)
    (stabilizerProjector_mul_self L) (trace_stabilizerProjector L) (norm_stabilizerVec L) ?_
  ext y z
  simp only [Matrix.mul_apply, pureState_apply]
  let r : ℂ := ((Real.sqrt (stabilizerProjector L x₀ x₀).re : ℝ) : ℂ)
  change (∑ w : Fin n → Bool,
      stabilizerProjector L y w *
        ((stabilizerProjector L w x₀ / r) * star (stabilizerProjector L z x₀ / r))) =
    (stabilizerProjector L y x₀ / r) * star (stabilizerProjector L z x₀ / r)
  have hfact :
      (∑ w : Fin n → Bool,
        stabilizerProjector L y w *
          ((stabilizerProjector L w x₀ / r) * star (stabilizerProjector L z x₀ / r))) =
      (∑ w : Fin n → Bool, stabilizerProjector L y w * stabilizerProjector L w x₀) *
        (r⁻¹ * star (stabilizerProjector L z x₀ / r)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hfact, ← Matrix.mul_apply, stabilizerProjector_mul_self L]
  ring

/-- Distinct stabilizer labels yield distinct pure stabilizer states up to global phase. -/
theorem pureState_stabilizerVec_injective {n : ℕ} :
    Function.Injective (fun L : UnitStabilizerLabel n => pureState (stabilizerVec L)) := by
  intro L₁ L₂ h
  dsimp only at h
  rw [pureState_stabilizerVec, pureState_stabilizerVec] at h
  exact stabilizerProjector_injective h

/-- **Simultaneous Pauli Eigen-Equation** ([KuengGross2015], arXiv:1510.02767v1, Theorem 3,
pp. 5–6): `hermPauliOp p *ᵥ stabilizerVec L = (-1)^{χ(p)} • stabilizerVec L` for every
`p ∈ L.lagrangian.carrier`. -/
theorem hermPauliOp_mulVec_stabilizerVec {n : ℕ} (L : UnitStabilizerLabel n)
    {p : PauliVec n} (hp : p ∈ L.lagrangian.carrier) :
    hermPauliOp p *ᵥ (stabilizerVec L).ofLp =
      (signVal (L.sign.bit ⟨p, hp⟩) : ℂ) • (stabilizerVec L).ofLp := by
  set x₀ := Classical.choose (exists_stabilizerProjector_diag_pos L)
  ext y
  have hcol := congrFun (congrFun (hermPauliOp_mul_stabilizerProjector L hp) y) x₀
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hcol
  change (∑ w : Fin n → Bool, hermPauliOp p y w *
      (stabilizerProjector L w x₀ / ((Real.sqrt (stabilizerProjector L x₀ x₀).re : ℝ) : ℂ))) =
    (signVal (L.sign.bit ⟨p, hp⟩) : ℂ) *
      (stabilizerProjector L y x₀ / ((Real.sqrt (stabilizerProjector L x₀ x₀).re : ℝ) : ℂ))
  have hlhs : (∑ w : Fin n → Bool, hermPauliOp p y w *
      (stabilizerProjector L w x₀ / ((Real.sqrt (stabilizerProjector L x₀ x₀).re : ℝ) : ℂ))) =
      (∑ w : Fin n → Bool, hermPauliOp p y w * stabilizerProjector L w x₀) /
        ((Real.sqrt (stabilizerProjector L x₀ x₀).re : ℝ) : ℂ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hlhs, hcol, mul_div_assoc]

/-- The unsigned stabilizer subspace of `stabilizerVec L` (in the sense of `StabilizerNullity`)
is exactly `L.lagrangian.carrier`. -/
theorem stabilizerSubspace_stabilizerVec {n : ℕ} (L : UnitStabilizerLabel n) :
    stabilizerSubspace (stabilizerVec L) = L.lagrangian.carrier := by
  have hne : stabilizerVec L ≠ 0 := fun h0 => by
    have h := norm_stabilizerVec L
    rw [h0, norm_zero] at h
    norm_num at h
  have hle : L.lagrangian.carrier ≤ stabilizerSubspace (stabilizerVec L) := by
    intro p hp
    rw [mem_stabilizerSubspace_iff hne]
    refine ⟨L.sign.bit ⟨p, hp⟩, ?_⟩
    rw [hermPauliOp_mulVec_stabilizerVec L hp]
    cases L.sign.bit ⟨p, hp⟩ <;> simp only [signVal_false, signVal_true, Complex.ofReal_one,
      Complex.ofReal_neg, Bool.false_eq_true, ↓reduceIte]
  have hdim_le : Module.finrank (ZMod 2) (stabilizerSubspace (stabilizerVec L)) ≤
      Module.finrank (ZMod 2) L.lagrangian.carrier := by
    rw [L.lagrangian.isLagrangian.2]
    exact finrank_stabilizerSubspace_le (stabilizerVec L)
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) hdim_le)).symm

/-- Every stabilizer state `stabilizerVec L` has stabilizer nullity `0`. -/
theorem stabilizerNullity_stabilizerVec {n : ℕ} (L : UnitStabilizerLabel n) :
    stabilizerNullity (stabilizerVec L) = 0 := by
  rw [stabilizerNullity, stabilizerSubspace_stabilizerVec, L.lagrangian.isLagrangian.2,
    Nat.sub_self]

/-! ### Section 4: Pauli expansion of `∑_{π ∈ S_3} permOperator 3 π` and Kueng–Gross 3-design -/

private def tensor3 {ι : Type*} (A B C : Matrix ι ι ℂ) :
    Matrix (Fin 3 → ι) (Fin 3 → ι) ℂ :=
  Matrix.of fun i j => A (i 0) (j 0) * B (i 1) (j 1) * C (i 2) (j 2)

private lemma matrixTensorPow_three_eq_tensor3 {ι : Type*} (A : Matrix ι ι ℂ) :
    matrixTensorPow 3 A = tensor3 A A A := by
  ext i j
  simp only [matrixTensorPow_apply, tensor3, Matrix.of_apply, Fin.prod_univ_three]

private lemma hermPauliOp_mul_entry_eq {n : ℕ} (p : PauliVec n) (x y u v : Fin n → Bool) :
    hermPauliOp p x y * hermPauliOp p u v =
      if y = x + (toZModSpace (Fin n)).symm p.fst ∧ v = u + (toZModSpace (Fin n)).symm p.fst then
        (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ x) : ℂ) *
          (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ v) : ℂ)
      else 0 := by
  have hxy : x = y + (toZModSpace (Fin n)).symm p.fst ↔
      y = x + (toZModSpace (Fin n)).symm p.fst := by
    constructor <;> rintro rfl <;> rw [add_assoc, BitString.add_self, add_zero]
  have hI : (-Complex.I) ^ yCount p * Complex.I ^ yCount p = 1 := by
    rw [← mul_pow]; simp only [neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  rw [congrFun (congrFun (hermPauliOp_isHermitian p).eq.symm x) y, hermPauliOp, ← pauliString,
    Matrix.conjTranspose_smul, Matrix.smul_apply, Matrix.smul_apply,
    conjTranspose_pauliString_apply, pauliString_apply, smul_eq_mul, smul_eq_mul, star_pow,
    Complex.star_def, Complex.conj_I]
  simp only [hxy]
  by_cases hy : y = x + (toZModSpace (Fin n)).symm p.fst <;>
    by_cases hv : v = u + (toZModSpace (Fin n)).symm p.fst <;>
    simp only [hy, hv, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
  rw [mul_mul_mul_comm, hI, one_mul]

private lemma sum_hermPauliOp_mul_entry {n : ℕ} (x y u v : Fin n → Bool) :
    (∑ p : PauliVec n, hermPauliOp p x y * hermPauliOp p u v) =
      if x = v ∧ y = u then (2 ^ n : ℂ) else 0 := by
  let e : (Fin n → Bool) × (Fin n → Bool) ≃ PauliVec n :=
    (toZModSpace (Fin n)).toEquiv.prodCongr (toZModSpace (Fin n)).toEquiv
  have horth : (∑ b : Fin n → Bool, (signVal (b ⬝ᵥ x) : ℂ) * signVal (b ⬝ᵥ v)) =
      if x = v then (2 ^ n : ℂ) else 0 := by
    have h := congrArg Complex.ofReal (sum_signVal_dotProduct_mul_signVal_dotProduct x v)
    simpa only [dotProduct_comm x, dotProduct_comm v, Fintype.card_fin, Complex.ofReal_sum,
      Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_zero] using h
  have hxa (a : Fin n → Bool) : y = x + a ↔ a = x + y := by
    constructor <;> rintro rfl <;> rw [← add_assoc, BitString.add_self, zero_add]
  have hcond : (v = u + (x + y) ∧ x = v) ↔ (x = v ∧ y = u) := by
    constructor
    · rintro ⟨hvu, rfl⟩
      refine ⟨rfl, ?_⟩
      have := congrArg (· + (x + y)) hvu
      rwa [← add_assoc x, BitString.add_self, zero_add, add_assoc u, BitString.add_self,
        add_zero] at this
    · rintro ⟨rfl, rfl⟩
      exact ⟨by rw [add_comm x y, ← add_assoc, BitString.add_self, zero_add], rfl⟩
  simp_rw [hermPauliOp_mul_entry_eq]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [e, Equiv.prodCongr_apply, Prod.map_apply, LinearEquiv.coe_toEquiv,
    LinearEquiv.symm_apply_apply, hxa, Finset.sum_ite_irrel, Finset.sum_const_zero, horth, ite_and,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [← ite_and, hcond]

private lemma permOperator_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ)
    (π σ : Equiv.Perm (Fin t)) :
    permOperator (ι := ι) t π * permOperator (ι := ι) t σ =
      permOperator (ι := ι) t (σ * π) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun r => i (π.symm r))]
  · simp only [permOperator_apply, Equiv.symm_apply_apply, implies_true, ↓reduceIte, one_mul,
      Equiv.Perm.mul_apply]
    exact if_congr ⟨fun h r => by simpa only [Equiv.symm_apply_apply] using h (π r),
      fun h r => by simpa only [Equiv.apply_symm_apply] using h (π.symm r)⟩ rfl rfl
  · intro k _ hk
    have hne : ¬ ∀ r, i r = k (π r) := fun h => hk (funext fun r => by
      simpa only [Equiv.apply_symm_apply] using (h (π.symm r)).symm)
    simp only [permOperator_apply, hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma tensor3_mul {ι : Type*} [Fintype ι] (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix ι ι ℂ) :
    tensor3 A₁ B₁ C₁ * tensor3 A₂ B₂ C₂ = tensor3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  let e : (ι × ι × ι) ≃ (Fin 3 → ι) :=
    { toFun := fun ⟨x, y, z⟩ r => match r with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => z
      invFun := fun f => (f 0, f 1, f 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun f => funext fun r =>
        match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl }
  ext i j
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, tensor3, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have h (x y z : ι) :
      A₁ (i 0) x * B₁ (i 1) y * C₁ (i 2) z * (A₂ x (j 0) * B₂ y (j 1) * C₂ z (j 2)) =
        (A₁ (i 0) x * A₂ x (j 0)) * ((B₁ (i 1) y * B₂ y (j 1)) * (C₁ (i 2) z * C₂ z (j 2))) := by
    ring
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul]; ring

private lemma permOperator_one_eq_tensor3 (n : ℕ) :
    permOperator (ι := Fin n → Bool) 3 1 =
      tensor3 (hermPauliOp 0) (hermPauliOp 0) (hermPauliOp 0) := by
  ext i j
  simp only [permOperator_apply, Equiv.Perm.coe_one, id_eq, tensor3, Matrix.of_apply,
    hermPauliOp_zero, Matrix.one_apply, Fin.forall_fin_succ, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
  by_cases h0 : i 0 = j 0 <;> by_cases h1 : i 1 = j 1 <;> by_cases h2 : i 2 = j 2 <;>
    simp only [h0, h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]

private lemma permOperator_swaps_eq_pauli (n : ℕ) :
    permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 1) =
        ((2 ^ n : ℂ)⁻¹) •
          ∑ p : PauliVec n, tensor3 (hermPauliOp p) (hermPauliOp p) (hermPauliOp 0) ∧
    permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 2) =
        ((2 ^ n : ℂ)⁻¹) •
          ∑ p : PauliVec n, tensor3 (hermPauliOp p) (hermPauliOp 0) (hermPauliOp p) ∧
    permOperator (ι := Fin n → Bool) 3 (Equiv.swap 1 2) =
        ((2 ^ n : ℂ)⁻¹) •
          ∑ p : PauliVec n, tensor3 (hermPauliOp 0) (hermPauliOp p) (hermPauliOp p) := by
  have h2ne : (2 ^ n : ℂ) ≠ 0 := by positivity
  have hswap (σ : Equiv.Perm (Fin 3)) (a b c : Fin 3)
      (hσ : σ a = b ∧ σ b = a ∧ σ c = c ∧ ∀ r : Fin 3, r = a ∨ r = b ∨ r = c)
      (M : PauliVec n → Matrix (Fin 3 → Fin n → Bool) (Fin 3 → Fin n → Bool) ℂ)
      (hM : ∀ p i j, M p i j = hermPauliOp p (i a) (j a) * hermPauliOp p (i b) (j b) *
        (if i c = j c then (1 : ℂ) else 0)) :
      permOperator (ι := Fin n → Bool) 3 σ = ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliVec n, M p := by
    ext i j
    have hiff : (∀ r : Fin 3, i r = j (σ r)) ↔ i a = j b ∧ i b = j a ∧ i c = j c :=
      ⟨fun h => ⟨by simpa only [hσ.1] using h a, by simpa only [hσ.2.1] using h b,
          by simpa only [hσ.2.2.1] using h c⟩,
        fun ⟨ha, hb, hc⟩ r => by
          rcases hσ.2.2.2 r with rfl | rfl | rfl <;>
            simp only [hσ.1, hσ.2.1, hσ.2.2.1, ha, hb, hc]⟩
    simp only [permOperator_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hiff, hM,
      ← Finset.sum_mul, sum_hermPauliOp_mul_entry]
    by_cases h0 : i a = j b <;> by_cases h1 : i b = j a <;> by_cases h2 : i c = j c <;>
      simp only [h0, h1, h2, eq_comm (a := j a) (b := i b), and_self, and_false, false_and,
        ↓reduceIte, mul_one, mul_zero, inv_mul_cancel₀ h2ne]
  refine ⟨hswap _ 0 1 2 (by decide) _ fun p i j => by
            simp only [tensor3, Matrix.of_apply, hermPauliOp_zero, Matrix.one_apply],
          hswap _ 0 2 1 (by decide) _ fun p i j => by
            simp only [tensor3, Matrix.of_apply, hermPauliOp_zero, Matrix.one_apply]; ring,
          hswap _ 1 2 0 (by decide) _ fun p i j => by
            simp only [tensor3, Matrix.of_apply, hermPauliOp_zero, Matrix.one_apply]; ring⟩

private lemma permOperator_cycle012_eq_pauli (n : ℕ) :
    permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 1 * Equiv.swap 1 2) =
      ((2 ^ (2 * n) : ℂ)⁻¹) • ∑ a : PauliVec n, ∑ b : PauliVec n,
        tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp a * hermPauliOp b) := by
  rw [show Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 2 by decide,
    ← permOperator_mul, (permOperator_swaps_eq_pauli n).2.1, (permOperator_swaps_eq_pauli n).2.2,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, ← pow_add, ← two_mul, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, tensor3_mul, hermPauliOp_zero, Matrix.mul_one, Matrix.one_mul]

private lemma permOperator_cycle021_eq_pauli (n : ℕ) :
    permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 2 * Equiv.swap 1 2) =
      ((2 ^ (2 * n) : ℂ)⁻¹) • ∑ a : PauliVec n, ∑ b : PauliVec n,
        tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp b * hermPauliOp a) := by
  rw [← permOperator_mul, (permOperator_swaps_eq_pauli n).2.2, (permOperator_swaps_eq_pauli n).2.1,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, ← pow_add, ← two_mul, Matrix.sum_mul,
    Finset.sum_comm]
  simp_rw [Matrix.mul_sum, tensor3_mul, hermPauliOp_zero, Matrix.mul_one, Matrix.one_mul]

private lemma permOperator_cycles_sum_eq_pauli (n : ℕ) :
    permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 1 * Equiv.swap 1 2) +
        permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 2 * Equiv.swap 1 2) =
      ∑ a : PauliVec n, ∑ b : PauliVec n,
        (if pauliSymp a b = 0 then (2 * ((2 ^ (2 * n) : ℂ)⁻¹)) * pauliMulPhase a b else 0) •
          tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b)) := by
  rw [permOperator_cycle012_eq_pauli, permOperator_cycle021_eq_pauli, ← smul_add,
    ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, tensor3, Matrix.of_apply, smul_eq_mul,
    hermPauliOp_mul a b, hermPauliOp_mul b a, add_comm b a, pauliMulPhase_comm b a,
    pauliSymp_comm b a]
  by_cases hc : pauliSymp a b = 0 <;> simp only [hc, ↓reduceIte] <;> ring

private lemma permOperator_one_and_swaps_doubleSum (n : ℕ) :
    tensor3 (hermPauliOp (0 : PauliVec n)) (hermPauliOp 0) (hermPauliOp 0) +
      ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliVec n, tensor3 (hermPauliOp p) (hermPauliOp p) (hermPauliOp 0) +
      ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliVec n, tensor3 (hermPauliOp p) (hermPauliOp 0) (hermPauliOp p) +
      ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliVec n, tensor3 (hermPauliOp 0) (hermPauliOp p) (hermPauliOp p) =
    ∑ a : PauliVec n, ∑ b : PauliVec n,
      ((if a = 0 ∧ b = 0 then (1 : ℂ) else 0) +
       (if a = b then ((2 ^ n : ℂ)⁻¹) else 0) +
       (if b = 0 then ((2 ^ n : ℂ)⁻¹) else 0) +
       (if a = 0 then ((2 ^ n : ℂ)⁻¹) else 0)) •
        tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b)) := by
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, add_zero, zero_add, pauliVec_add_self, Finset.smul_sum]

private lemma sum_permOperator_three_eq_pauli (n : ℕ) :
    (∑ π : Equiv.Perm (Fin 3), permOperator (ι := Fin n → Bool) 3 π) =
      ∑ a : PauliVec n, ∑ b : PauliVec n,
        (if pauliSymp a b = 0 then
          ((if a = 0 ∧ b = 0 then (1 : ℂ) else 0) +
           (if a = b then ((2 ^ n : ℂ)⁻¹) else 0) +
           (if b = 0 then ((2 ^ n : ℂ)⁻¹) else 0) +
           (if a = 0 then ((2 ^ n : ℂ)⁻¹) else 0) +
           2 * ((2 ^ (2 * n) : ℂ)⁻¹)) * pauliMulPhase a b
        else 0) • tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b)) := by
  have hswaps := permOperator_swaps_eq_pauli n
  rw [sum_perm_fin3, add_assoc _ (permOperator 3 (Equiv.swap 0 1 * Equiv.swap 1 2)),
    permOperator_one_eq_tensor3, hswaps.1, hswaps.2.1, hswaps.2.2,
    permOperator_one_and_swaps_doubleSum, permOperator_cycles_sum_eq_pauli]
  simp_rw [← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg (· • _) ?_
  by_cases hc : pauliSymp a b = 0
  · rw [ite_eq_left hc, ite_eq_left hc, add_mul, add_mul, add_mul, add_mul]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hab : a = b <;>
      simp only [ha, hb, hab, and_self, and_false, false_and, ↓reduceIte, pauliMulPhase_zero_left,
        pauliMulPhase_zero_right, pauliMulPhase_self, mul_one, zero_mul]
  · simp only [hc, show a ≠ 0 from fun h => hc (h ▸ pauliSymp_zero_left b),
      show b ≠ 0 from fun h => hc (h ▸ pauliSymp_zero_right a),
      show a ≠ b from fun h => hc (h ▸ pauliSymp_self a), false_and, ↓reduceIte, add_zero]

private lemma stabilizerProjector_tensorPow_three {n : ℕ} (L : UnitStabilizerLabel n) :
    matrixTensorPow 3 (stabilizerProjector L) =
      ((2 ^ (3 * n) : ℂ)⁻¹) • ∑ a : PauliVec n, ∑ b : PauliVec n, ∑ c : PauliVec n,
        (stabilizerCoeff L a * stabilizerCoeff L b * stabilizerCoeff L c) •
          tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp c) := by
  rw [matrixTensorPow_three_eq_tensor3]
  ext i j
  simp only [tensor3, Matrix.of_apply, stabilizerProjector, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  rw [show ((2 ^ (3 * n) : ℂ)⁻¹) = ((2 ^ n : ℂ)⁻¹) * ((2 ^ n : ℂ)⁻¹) * ((2 ^ n : ℂ)⁻¹) by
    rw [show 3 * n = n + n + n by omega, pow_add, pow_add, mul_inv, mul_inv]]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => (by ring :
          stabilizerCoeff L a * stabilizerCoeff L b * stabilizerCoeff L c *
              (hermPauliOp a (i 0) (j 0) * hermPauliOp b (i 1) (j 1) * hermPauliOp c (i 2) (j 2)) =
            (stabilizerCoeff L a * hermPauliOp a (i 0) (j 0)) *
              ((stabilizerCoeff L b * hermPauliOp b (i 1) (j 1)) *
                (stabilizerCoeff L c * hermPauliOp c (i 2) (j 2))))]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring

open scoped Classical in
private lemma sum_sign_stabilizerCoeff_triple {n : ℕ} (S : LagrangianSubspace n) :
    (∑ χ : CompatibleSign S.carrier, ∑ a : PauliVec n, ∑ b : PauliVec n, ∑ c : PauliVec n,
      (stabilizerCoeff ⟨S, χ⟩ a * stabilizerCoeff ⟨S, χ⟩ b * stabilizerCoeff ⟨S, χ⟩ c) •
        tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp c)) =
    ∑ a : PauliVec n, ∑ b : PauliVec n,
      (if a ∈ S.carrier ∧ b ∈ S.carrier then (2 ^ n : ℂ) * pauliMulPhase a b else 0) •
        tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b)) := by
  have hinner (a b c : PauliVec n) : (∑ χ : CompatibleSign S.carrier,
        stabilizerCoeff ⟨S, χ⟩ a * stabilizerCoeff ⟨S, χ⟩ b * stabilizerCoeff ⟨S, χ⟩ c) =
        if c = a + b then
          if a ∈ S.carrier ∧ b ∈ S.carrier then (2 ^ n : ℂ) * pauliMulPhase a b else 0
        else 0 := by
    by_cases ha : a ∈ S.carrier
    · by_cases hb : b ∈ S.carrier
      · by_cases hc : c ∈ S.carrier
        · have h := sum_compatibleSign_triple S.isLagrangian.1 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
          rw [S.isLagrangian.2] at h
          simpa only [stabilizerCoeff_of_mem ⟨S, _⟩ ha, stabilizerCoeff_of_mem ⟨S, _⟩ hb,
            stabilizerCoeff_of_mem ⟨S, _⟩ hc, ha, hb, and_self, ↓reduceIte, Subtype.ext_iff,
            Submodule.coe_add] using h
        · have hne : c ≠ a + b := fun h => hc (h ▸ S.carrier.add_mem ha hb)
          simp only [stabilizerCoeff_of_notMem ⟨S, _⟩ hc, mul_zero, Finset.sum_const_zero, hne,
            ↓reduceIte]
      · simp only [stabilizerCoeff_of_notMem ⟨S, _⟩ hb, mul_zero, zero_mul, Finset.sum_const_zero,
          hb, and_false, ↓reduceIte, ite_self]
    · simp only [stabilizerCoeff_of_notMem ⟨S, _⟩ ha, zero_mul, Finset.sum_const_zero, ha,
        false_and, ↓reduceIte, ite_self]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (CompatibleSign S.carrier))),
    ← Finset.sum_smul, hinner]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

open scoped Classical in
private lemma stabilizer_thirdMoment_pauli_expansion (n : ℕ) :
    (∑ L : UnitStabilizerLabel n,
        ((Fintype.card (UnitStabilizerLabel n) : ℂ))⁻¹ •
          matrixTensorPow 3 (stabilizerProjector L)) =
      ∑ a : PauliVec n, ∑ b : PauliVec n,
        (((2 ^ (3 * n) : ℂ)⁻¹) *
          (((Finset.univ.filter fun S : LagrangianSubspace n =>
              a ∈ S.carrier ∧ b ∈ S.carrier).card : ℂ) /
            (lagrangianCount n : ℂ)) * pauliMulPhase a b) •
          tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b)) := by
  have hcardU : ((Fintype.card (UnitStabilizerLabel n) : ℂ))⁻¹ =
      ((2 ^ n : ℂ)⁻¹) * ((lagrangianCount n : ℂ)⁻¹) := by
    rw [stabilizerStates_card, ← lagrangianCount]; push_cast; rw [mul_inv]
  simp_rw [stabilizerProjector_tensorPow_three, smul_smul, ← Finset.smul_sum]
  rw [← (unitStabilizerLabelEquivSigma n).symm.sum_comp, Fintype.sum_sigma]
  simp_rw [unitStabilizerLabelEquivSigma, Equiv.coe_fn_symm_mk, sum_sign_stabilizerCoeff_triple]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_smul, smul_smul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcardU]
  congr 1
  have h2ne : (2 ^ n : ℂ) ≠ 0 := by positivity
  field_simp [h2ne]

private lemma lagrangianCount_ratio_one {n : ℕ} (hn : 1 ≤ n) :
    (lagrangianCount (n - 1) : ℂ) / (lagrangianCount n : ℂ) = ((2 ^ n : ℂ) + 1)⁻¹ := by
  have hrec : (lagrangianCount n : ℂ) = (lagrangianCount (n - 1) : ℂ) * ((2 ^ n : ℂ) + 1) := by
    have h := lagrangianCount_succ (n - 1); rw [Nat.sub_add_cancel hn] at h; exact_mod_cast h
  have hlag1 : (lagrangianCount (n - 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (lagrangianCount_pos (n - 1)))
  have h21 : (2 ^ n : ℂ) + 1 ≠ 0 := by positivity
  rw [hrec]; field_simp [hlag1, h21]

private lemma lagrangianCount_ratio_two {n : ℕ} (hn : 2 ≤ n) :
    (lagrangianCount (n - 2) : ℂ) / (lagrangianCount n : ℂ) =
      2 / (((2 ^ n : ℂ) + 1) * ((2 ^ n : ℂ) + 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, lagrangianCount_succ (m + 1), lagrangianCount_succ m]
  have hm : (lagrangianCount m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (lagrangianCount_pos m))
  push_cast
  have h1 : (2 : ℂ) ^ (m + 1) + 1 ≠ 0 := by positivity
  have h2 : (2 : ℂ) ^ (m + 2) + 1 ≠ 0 := by positivity
  have h3 : (2 : ℂ) ^ (m + 2) + 2 ≠ 0 := by positivity
  field_simp [hm, h1, h2, h3]
  rw [pow_succ _ (m + 1)]
  ring

open scoped Classical in
private lemma lagrangian_coeff_eq_perm_coeff (n : ℕ) (a b : PauliVec n) :
    (((2 ^ (3 * n) : ℂ)⁻¹) *
      (((Finset.univ.filter fun S : LagrangianSubspace n =>
          a ∈ S.carrier ∧ b ∈ S.carrier).card : ℂ) /
        (lagrangianCount n : ℂ)) * pauliMulPhase a b) =
      ((Nat.ascFactorial (Fintype.card (Fin n → Bool)) 3 : ℂ))⁻¹ *
        (if pauliSymp a b = 0 then
          ((if a = 0 ∧ b = 0 then (1 : ℂ) else 0) +
           (if a = b then ((2 ^ n : ℂ)⁻¹) else 0) +
           (if b = 0 then ((2 ^ n : ℂ)⁻¹) else 0) +
           (if a = 0 then ((2 ^ n : ℂ)⁻¹) else 0) +
           2 * ((2 ^ (2 * n) : ℂ)⁻¹)) * pauliMulPhase a b
        else 0) := by
  have hasc : ((Nat.ascFactorial (Fintype.card (Fin n → Bool)) 3 : ℕ) : ℂ) =
      (2 ^ n : ℂ) * ((2 ^ n : ℂ) + 1) * ((2 ^ n : ℂ) + 2) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, mul_one, Nat.cast_mul, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [hasc]
  by_cases hc : pauliSymp a b = 0
  · rw [ite_eq_left hc, card_lagrangian_containing_pair a b hc]
    have hcases := finrank_span_pair_cases a b
    have hle := isotropic_finrank_le _ (isIsotropic_span_pair hc)
    have h2ne : (2 ^ n : ℂ) ≠ 0 := by positivity
    have h21 : (2 ^ n : ℂ) + 1 ≠ 0 := by positivity
    have h22 : (2 ^ n : ℂ) + 2 ≠ 0 := by positivity
    by_cases h0 : a = 0 ∧ b = 0
    · rw [hcases.1 h0, Nat.sub_zero,
        div_self (Nat.cast_ne_zero.mpr (ne_of_gt (lagrangianCount_pos n))), mul_one]
      simp only [h0.1, h0.2, and_self, ↓reduceIte, pow_mul']
      field_simp [h2ne, h21, h22]; ring
    · by_cases h1 : (a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = a)
      · have hfr := hcases.2.1 h1
        rw [hfr, lagrangianCount_ratio_one (hfr ▸ hle), pow_mul', pow_mul']
        rcases h1 with ⟨ha, rfl⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩ <;>
          simp only [*, eq_comm, false_and, and_false, ↓reduceIte, zero_add, add_zero] <;>
          field_simp [h2ne, h21, h22]
      · have h2 : a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by tauto
        have hfr := hcases.2.2 h2
        rw [hfr, lagrangianCount_ratio_two (hfr ▸ hle)]
        simp only [h2.1, h2.2.1, h2.2.2, false_and, ↓reduceIte, zero_add, pow_mul']
        field_simp [h2ne, h21, h22]
  · have hempty : (Finset.univ.filter fun S : LagrangianSubspace n =>
        a ∈ S.carrier ∧ b ∈ S.carrier) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun S _ ⟨haS, hbS⟩ => hc (S.isLagrangian.1 haS b hbS)
    rw [ite_eq_right hc, hempty, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero, zero_mul,
      mul_zero]

/-- **Kueng–Gross Exact Third-Moment Identity** ([KuengGross2015], arXiv:1510.02767v1,
Corollary 1(2) for `d = 2`, p. 2): the uniform average of `(|ψ_L⟩⟨ψ_L|)^{⊗ 3}` over all `n`-qubit
stabilizer states equals `(Nat.ascFactorial (2^n) 3)⁻¹ • ∑_{π ∈ S_3} W_π` for every `n : ℕ`.
This third-moment identity on `Sym^3((ℂ^2)^{⊗ n})` is the operator-theoretic form of the
frame-potential Welch bound characterization in Definition 1, Theorem 1, and Theorem 2
(pp. 2, 9–10). -/
theorem stabilizerStates_thirdMoment (n : ℕ) :
    (∑ L : UnitStabilizerLabel n,
        ((Fintype.card (UnitStabilizerLabel n) : ℂ))⁻¹ •
          matrixTensorPow 3 (pureState (stabilizerVec L))) =
      ((Nat.ascFactorial (Fintype.card (Fin n → Bool)) 3 : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin 3), permOperator (ι := Fin n → Bool) 3 π := by
  simp_rw [pureState_stabilizerVec]
  rw [stabilizer_thirdMoment_pauli_expansion, sum_permOperator_three_eq_pauli, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, lagrangian_coeff_eq_perm_coeff n a b]

/-- **Kueng–Gross (2015) `n`-Qubit Stabilizer Projective 3-Design** ([KuengGross2015],
arXiv:1510.02767v1, Corollary 1(2) for `d = 2`, p. 2): the uniform ensemble over all
`2^n ∏_{j=0}^{n-1} (2^{j+1} + 1)` distinct unit `n`-qubit stabilizer states forms an exact
`Projective3Design` on `(ℂ^2)^{⊗ n}` for every `n : ℕ`. -/
@[expose] noncomputable def stabilizerStatesProjective3Design (n : ℕ) :
    Projective3Design (Fin n → Bool) (UnitStabilizerLabel n) where
  weight _ := (Fintype.card (UnitStabilizerLabel n) : ℝ)⁻¹
  state := stabilizerVec
  weight_nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_weight := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt (stabilizerStates_card_pos n)))]
  norm_state := norm_stabilizerVec
  thirdMoment := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using stabilizerStates_thirdMoment n

/-- Uniform weight formula for `stabilizerStatesProjective3Design`. -/
@[simp] theorem stabilizerStatesProjective3Design_weight (n : ℕ) (L : UnitStabilizerLabel n) :
    (stabilizerStatesProjective3Design n).weight L =
      (Fintype.card (UnitStabilizerLabel n) : ℝ)⁻¹ :=
  rfl

/-- State-vector formula for `stabilizerStatesProjective3Design`. -/
@[simp] theorem stabilizerStatesProjective3Design_state (n : ℕ) (L : UnitStabilizerLabel n) :
    (stabilizerStatesProjective3Design n).state L = stabilizerVec L :=
  rfl

end

end Cslib.Quantum
