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

attribute [local simp] pauliSymp_add_left pauliSymp_add_right pauliSymp_smul_left
  pauliSymp_smul_right pauliSymp_self

private lemma sup_span_singleton_eq_of_mem {n : ℕ} {I J : Submodule (ZMod 2) (PauliVec n)}
    (hIJ : I ≤ J) (hdim : Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1)
    {v : PauliVec n} (hvJ : v ∈ J) (hvI : v ∉ I) :
    I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) = J :=
  Submodule.eq_of_le_of_finrank_eq
    (sup_le hIJ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvJ)))
    (by rw [Submodule.finrank_sup_span_singleton hvI, hdim])

open scoped Classical in
private lemma card_filter_mem_submodule {n : ℕ} (U : Submodule (ZMod 2) (PauliVec n)) :
    (Finset.univ.filter (· ∈ U)).card = 2 ^ Module.finrank (ZMod 2) U := by
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

open scoped Classical in
private lemma card_sdiff_submodules {n : ℕ} {I W : Submodule (ZMod 2) (PauliVec n)}
    (hIW : I ≤ W) :
    (Finset.univ.filter fun v : PauliVec n => v ∈ W ∧ v ∉ I).card =
      2 ^ Module.finrank (ZMod 2) W - 2 ^ Module.finrank (ZMod 2) I := by
  have heq : (Finset.univ.filter fun v : PauliVec n => v ∈ W ∧ v ∉ I) =
      (Finset.univ.filter (· ∈ W)) \ (Finset.univ.filter (· ∈ I)) := by
    ext v
    simp
  rw [heq, Finset.card_sdiff_of_subset (Finset.monotone_filter_right _ fun _ _ h => hIW h),
    card_filter_mem_submodule, card_filter_mem_submodule]

open scoped Classical in
private lemma card_submodules_step_fiber {n : ℕ} {I W : Submodule (ZMod 2) (PauliVec n)}
    {J : Submodule (ZMod 2) (PauliVec n)} (hIJ : I ≤ J) (hJW : J ≤ W)
    (hdim : Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1) :
    ((Finset.univ.filter fun v : PauliVec n => v ∈ W ∧ v ∉ I).filter
        fun v => I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) = J).card =
      2 ^ Module.finrank (ZMod 2) I := by
  rw [show ((Finset.univ.filter fun v : PauliVec n => v ∈ W ∧ v ∉ I).filter
        fun v => I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) = J) =
      Finset.univ.filter fun v : PauliVec n => v ∈ J ∧ v ∉ I by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨_, hvI⟩, h⟩ =>
            ⟨h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v), hvI⟩,
          fun ⟨hvJ, hvI⟩ => ⟨⟨hJW hvJ, hvI⟩, sup_span_singleton_eq_of_mem hIJ hdim hvJ hvI⟩⟩,
    card_sdiff_submodules hIJ, hdim, pow_succ]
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
  let T := (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩
  have hsum : (Finset.univ.filter fun v : PauliVec n => v ∈ W ∧ v ∉ I).card =
      T.card * 2 ^ Module.finrank (ZMod 2) I := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v => I ⊔ Submodule.span (ZMod 2) {v}) (t := T)
      fun v hv => by
        obtain ⟨hvW, hvI⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_map.mpr ⟨⟨_, le_sup_left,
          sup_le hIW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)),
          Submodule.finrank_sup_span_singleton hvI⟩, Finset.mem_univ _, rfl⟩,
      Finset.sum_congr rfl fun J hJ => by
        obtain ⟨⟨_, hIJ, hJW, hdim⟩, _, rfl⟩ := Finset.mem_map.mp hJ
        simpa only [Function.Embedding.coeFn_mk] using card_submodules_step_fiber hIJ hJW hdim,
      Finset.sum_const, smul_eq_mul]
  rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card,
    card_sdiff_submodules hIW] at hsum
  exact Nat.eq_of_mul_eq_mul_right (by positivity) <| hsum.symm.trans <| by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (Submodule.finrank_mono hIW)]

private lemma isIsotropic_of_le_sympOrth_of_finrank_succ {n : ℕ}
    {I J : Submodule (ZMod 2) (PauliVec n)} (hI : IsIsotropic I)
    (hIJ : I ≤ J) (hJW : J ≤ sympOrth I)
    (hdim : Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1) :
    IsIsotropic J := by
  obtain ⟨v, hvJ, hvI⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hIJ fun h => by
    subst h
    omega)
  rw [← sup_span_singleton_eq_of_mem hIJ hdim hvJ hvI, isIsotropic_iff]
  intro p hp q hq
  rcases Submodule.mem_sup.mp hp with ⟨p₁, hp₁, _, hp₂, rfl⟩
  rcases Submodule.mem_sup.mp hq with ⟨q₁, hq₁, _, hq₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hp₂ with ⟨cp, rfl⟩
  rcases Submodule.mem_span_singleton.mp hq₂ with ⟨cq, rfl⟩
  simp [hI hp₁ q₁ hq₁, pauliSymp_comm p₁ v, hJW hvJ p₁ hp₁, hJW hvJ q₁ hq₁]

open scoped Classical in
private lemma card_lagrangian_step_in_lagrangian {n m : ℕ}
    {I : Submodule (ZMod 2) (PauliVec n)} (hdim : Module.finrank (ZMod 2) I + (m + 1) = n)
    (L : { L : LagrangianSubspace n // I ≤ L.carrier }) :
    Nat.card { J : { J : Submodule (ZMod 2) (PauliVec n) //
        I ≤ J ∧ J ≤ sympOrth I ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 } //
        J.val ≤ L.val.carrier } = 2 ^ (m + 1) - 1 := by
  have hC := card_submodules_step L.property
  rw [L.val.isLagrangian.2, show n - Module.finrank (ZMod 2) I = m + 1 by omega] at hC
  exact (Nat.card_congr ⟨fun J => ⟨J.val.val, J.val.property.1, J.property, J.val.property.2.2⟩,
    fun J => ⟨⟨J.val, J.property.1,
      J.property.2.1.trans (L.val.isLagrangian.1.trans (sympOrth_antitone L.property)),
      J.property.2.2⟩, J.property.2.1⟩, fun _ => rfl, fun _ => rfl⟩).trans hC

open scoped Classical in
private lemma card_isotropic_step_above {n m : ℕ} {I : Submodule (ZMod 2) (PauliVec n)}
    (hI : IsIsotropic I) (hdim : Module.finrank (ZMod 2) I + (m + 1) = n) :
    Nat.card { J : Submodule (ZMod 2) (PauliVec n) //
      I ≤ J ∧ J ≤ sympOrth I ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 } =
      (2 ^ (m + 1) - 1) * (2 ^ (m + 1) + 1) := by
  have hdimOrth := finrank_sympOrth_add_finrank I
  rw [card_submodules_step hI, show Module.finrank (ZMod 2) (sympOrth I) -
    Module.finrank (ZMod 2) I = 2 * (m + 1) by omega, two_mul, pow_add,
    Nat.sub_mul, one_mul, mul_add, mul_one, ← Nat.sub_sub, Nat.add_sub_cancel]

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
      ⟨⟨⟨⟨I, hI, by omega⟩, le_rfl⟩⟩, fun ⟨L, hIL⟩ => Subtype.ext <| LagrangianSubspace.ext <|
        (Submodule.eq_of_le_of_finrank_eq hIL (by rw [L.isLagrangian.2]; omega)).symm⟩
    simp [lagrangianCount]
  | succ m ih =>
    intro I hI hdim
    let A := { J : Submodule (ZMod 2) (PauliVec n) //
      I ≤ J ∧ J ≤ sympOrth I ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 }
    let B := { L : LagrangianSubspace n // I ≤ L.carrier }
    let _ : Fintype A := Fintype.ofFinite _
    let _ : Fintype B := Fintype.ofFinite _
    have hcount := Finset.card_mul_eq_card_mul (fun (J : A) (L : B) => J.val ≤ L.val.carrier)
      (s := Finset.univ) (t := Finset.univ) (m := lagrangianCount m) (n := 2 ^ (m + 1) - 1)
      (fun J _ => by
        rw [Finset.bipartiteAbove, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
          ← ih J.val (isIsotropic_of_le_sympOrth_of_finrank_succ hI J.property.1 J.property.2.1
            J.property.2.2) (by rw [J.property.2.2]; omega)]
        exact Nat.card_congr ⟨fun L => ⟨L.val.val, L.property⟩,
          fun L => ⟨⟨L.val, J.property.1.trans L.property⟩, L.property⟩,
          fun _ => rfl, fun _ => rfl⟩)
      (fun L _ => by
        rw [Finset.bipartiteBelow, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact card_lagrangian_step_in_lagrangian hdim L)
    rw [Finset.card_univ, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      card_isotropic_step_above hI hdim] at hcount
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero m) (by omega : 1 < 2)))
      (by rw [← hcount, lagrangianCount_succ]; ring)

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
  simpa only [finrank_bot, Nat.sub_zero, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => bot_le),
    Nat.card_eq_fintype_card] using
    card_lagrangian_containing (⊥ : Submodule (ZMod 2) (PauliVec n)) bot_le

private lemma isIsotropic_span_pair {n : ℕ} {a b : PauliVec n} (hcomm : pauliSymp a b = 0) :
    IsIsotropic (Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))) := by
  intro p hp q hq
  rcases Submodule.mem_span_pair.mp hp with ⟨ca, cb, rfl⟩
  rcases Submodule.mem_span_pair.mp hq with ⟨da, db, rfl⟩
  simp [hcomm, pauliSymp_comm b a]

open scoped Classical in
private lemma card_lagrangian_containing_pair {n : ℕ} (a b : PauliVec n)
    (hcomm : pauliSymp a b = 0) :
    (Finset.univ.filter fun L : LagrangianSubspace n => a ∈ L.carrier ∧ b ∈ L.carrier).card =
      lagrangianCount (n - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set _))) := by
  let _ : Fintype { L : LagrangianSubspace n // Submodule.span (ZMod 2) {a, b} ≤ L.carrier } :=
    Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Submodule.span_le,
    Set.pair_subset_iff, SetLike.mem_coe] using
    card_lagrangian_containing (Submodule.span (ZMod 2) {a, b}) (isIsotropic_span_pair hcomm)

private lemma finrank_span_pair_cases {n : ℕ} (a b : PauliVec n) :
    (a = 0 ∧ b = 0 →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))) = 0) ∧
    ((a ≠ 0 ∧ b = 0 ∨ a = 0 ∧ b ≠ 0 ∨ a ≠ 0 ∧ b = a) →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))) = 1) ∧
    (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))) = 2) := by
  refine ⟨fun ⟨h1, h2⟩ => by simp [h1, h2], ?_, fun ⟨ha, hb, hab⟩ => ?_⟩
  · rintro (⟨ha, rfl⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩)
    · rw [Set.pair_comm, Submodule.span_insert_zero, finrank_span_singleton ha]
    · rw [Submodule.span_insert_zero, finrank_span_singleton hb]
    · rw [Set.pair_eq_singleton, finrank_span_singleton ha]
  · have hnotmem : b ∉ Submodule.span (ZMod 2) ({a} : Set (PauliVec n)) := fun h => by
      rcases Submodule.mem_span_singleton.mp h with ⟨c, hc⟩
      rcases ZMod.eq_zero_or_one c with rfl | rfl <;> simp_all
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
  cases hb : χ.bit 0
  · rfl
  · simp [hb] at h
    norm_num at h

private def orderedVecSum {n k : ℕ} (g : Fin k → PauliVec n)
    (a : Fin k → Bool) : List (Fin k) → PauliVec n
  | [] => 0
  | i :: is => (if a i then g i else 0) + orderedVecSum g a is

private lemma pauliListProd_eq_sign_smul {n k : ℕ} {g : Fin k → PauliVec n}
    (hcomm : ∀ i j, pauliSymp (g i) (g j) = 0) (a : Fin k → Bool) (l : List (Fin k)) :
    ∃ s : Bool, pauliListProd (fun i => hermPauliOp (g i)) a l =
      (signVal s : ℂ) • hermPauliOp (orderedVecSum g a l) := by
  have horth (i : Fin k) (l' : List (Fin k)) : pauliSymp (g i) (orderedVecSum g a l') = 0 := by
    induction l' with
    | nil => exact pauliSymp_zero_right _
    | cons j js ih => cases h : a j <;> simp [orderedVecSum, ih, h, hcomm i j]
  induction l with
  | nil => exact ⟨false, by simp [pauliListProd, orderedVecSum]⟩
  | cons i is ih =>
    rcases ih with ⟨s, hs⟩
    cases hi : a i
    · exact ⟨s, by simp [pauliListProd, orderedVecSum, hi, hs]⟩
    · rcases pauliMulPhase_eq_one_or_neg_one (horth i is) with hβ | hβ
      · exact ⟨s, by simp [pauliListProd, orderedVecSum, hi, hs, hermPauliOp_mul, hβ]⟩
      · exact ⟨!s, by simp [pauliListProd, orderedVecSum, hi, hs, hermPauliOp_mul, hβ]⟩

private lemma orderedVecSum_finRange {n k : ℕ} (g : Fin k → PauliVec n) (v : Fin k → ZMod 2) :
    orderedVecSum g (fun i => decide (v i = 1)) (List.finRange k) = ∑ i : Fin k, v i • g i := by
  rw [Fin.sum_univ_def]
  suffices ∀ l : List (Fin k),
      orderedVecSum g (fun i => decide (v i = 1)) l = (l.map fun i => v i • g i).sum from this _
  intro l
  induction l with
  | nil => rfl
  | cons i is ih =>
    rcases ZMod.eq_zero_or_one (v i) with h | h <;> simp [orderedVecSum, ih, h]

/-- Every isotropic subspace `S ≤ PauliVec n` admits at least one compatible sign assignment. -/
theorem exists_compatibleSign {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (hS : IsIsotropic S) : Nonempty (CompatibleSign S) := by
  let b := Module.finBasis (ZMod 2) S
  let g : Fin _ → PauliVec n := fun i => (b i).val
  let mask : S → Fin _ → Bool := fun p i => decide (b.repr p i = 1)
  have hcomm (i j) : pauliSymp (g i) (g j) = 0 := hS (b i).property _ (b j).property
  have hsum (p : S) : orderedVecSum g (mask p) (List.finRange _) = p.val := by
    rw [orderedVecSum_finRange]
    simpa only [Submodule.coe_sum, SetLike.val_smul, g] using congrArg Subtype.val (b.sum_repr p)
  choose s hs using fun p => pauliListProd_eq_sign_smul hcomm (mask p) (List.finRange _)
  refine ⟨⟨s, fun p q => ?_⟩⟩
  have hprod := pauliListProd_mul (mask p) (mask q) (List.finRange _)
    (fun i _ j _ => by rw [hermPauliOp_mul_comm_iff, hcomm i j, ite_eq_left rfl, one_smul])
    (fun i _ => hermPauliOp_mul_self (g i))
  have hmask : (fun i => xor (mask p i) (mask q i)) = mask (p + q) := funext fun i => by
    simp only [mask, map_add, add_apply]
    rcases ZMod.eq_zero_or_one (b.repr p i) with hp | hp <;>
      rcases ZMod.eq_zero_or_one (b.repr q i) with hq | hq <;> simp [hp, hq]
  rw [hmask, hs p, hs q, hs (p + q), hsum p, hsum q, hsum (p + q), Matrix.smul_mul,
    Matrix.mul_smul, hermPauliOp_mul, smul_smul, smul_smul] at hprod
  linear_combination (signVal (s p) : ℂ) * signVal (s q) *
      (-pauliMulPhase_mul_self (hS p.property _ q.property)) +
    pauliMulPhase p.val q.val * smul_hermPauliOp_inj hprod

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
  have hsplit (a b : Bool) : (signVal a : ℂ) = signVal (xor a b) * signVal b := by
    cases a <;> cases b <;> norm_num [signVal]
  have hne (b : Bool) : (signVal b : ℂ) ≠ 0 := by cases b <;> norm_num [signVal]
  have heq : (signVal (xor (χ.bit p) (χ₀.bit p)) : ℂ) * signVal (xor (χ.bit q) (χ₀.bit q)) =
      signVal (xor (χ.bit (p + q)) (χ₀.bit (p + q))) :=
    mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (hne (χ₀.bit p)) (hne (χ₀.bit q)))
        (hne (χ₀.bit (p + q)))) <| by
      have h1 := χ.mul_compat p q
      rw [hsplit (χ.bit p) (χ₀.bit p), hsplit (χ.bit q) (χ₀.bit q),
        hsplit (χ.bit (p + q)) (χ₀.bit (p + q))] at h1
      linear_combination (signVal (χ₀.bit (p + q)) : ℂ) * h1 -
        (signVal (xor (χ.bit (p + q)) (χ₀.bit (p + q))) : ℂ) * (signVal (χ₀.bit (p + q)) : ℂ) *
          χ₀.mul_compat p q
  revert heq
  generalize xor (χ.bit p) (χ₀.bit p) = a, xor (χ.bit q) (χ₀.bit q) = b,
    xor (χ.bit (p + q)) (χ₀.bit (p + q)) = c
  cases a <;> cases b <;> cases c <;> intro h <;> first | decide | norm_num [signVal] at h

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
    simp [card_compatibleSign hS]
  · rw [ite_eq_right hp]
    have : Finite (Module.Dual (ZMod 2) S) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let _ : Fintype (Module.Dual (ZMod 2) S) := Fintype.ofFinite _
    let b := Module.finBasis (ZMod 2) S
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, b.repr p i₀ ≠ 0 :=
      Finsupp.ne_iff.mp fun h => hp (b.repr.injective (h.trans (map_zero _).symm))
    have hφ₁ : b.coord i₀ p = 1 := ZMod.eq_one_of_ne_zero hi₀
    rw [← (dual_equiv_compatibleSign χ₀).sum_comp]
    set σ := ∑ φ : Module.Dual (ZMod 2) S, (signVal ((dual_equiv_compatibleSign χ₀ φ).bit p) : ℂ)
    have hneg : σ = -σ := by
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.addLeft (b.coord i₀))]
      refine Finset.sum_congr rfl fun φ _ => ?_
      change (signVal (xor (decide (φ p ≠ 0)) (χ₀.bit p)) : ℂ) =
        -(signVal (xor (decide ((b.coord i₀ + φ) p ≠ 0)) (χ₀.bit p)) : ℂ)
      rw [LinearMap.add_apply, hφ₁]
      rcases ZMod.eq_zero_or_one (φ p) with ha | ha <;> cases χ₀.bit p <;>
        simp [ha, CharTwo.add_self_eq_zero, signVal]
    exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * σ = 0)).resolve_left two_ne_zero

/-- **Third-Order Character Orthogonality on Compatible Signs:** summing
`(-1)^{χ(a) + χ(b) + χ(c)}` over all `χ : CompatibleSign S` keeps only `c = a + b`, with exact
weight `2^(dim S) * pauliMulPhase a b`. -/
theorem sum_compatibleSign_triple {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (hS : IsIsotropic S) (a b c : S) :
    (∑ χ : CompatibleSign S,
        (signVal (χ.bit a) : ℂ) * (signVal (χ.bit b) : ℂ) * (signVal (χ.bit c) : ℂ)) =
      if c = a + b then (2 ^ Module.finrank (ZMod 2) S : ℂ) * pauliMulPhase a.val b.val else 0 := by
  have hterm (χ : CompatibleSign S) :
      (signVal (χ.bit a) : ℂ) * signVal (χ.bit b) * signVal (χ.bit c) =
        pauliMulPhase a.val b.val * pauliMulPhase (a + b).val c.val *
          signVal (χ.bit (a + b + c)) := by
    rw [χ.mul_compat a b, mul_assoc, χ.mul_compat (a + b) c]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_compatibleSign_single hS (a + b + c)]
  by_cases hcab : c = a + b
  · subst hcab
    rw [show a + b + (a + b) = 0 from Subtype.ext (pauliVec_add_self (a + b).val)]
    simp [mul_comm]
  · have hne : a + b + c ≠ 0 := fun h => hcab <| Subtype.ext <| by
      have h' := congrArg (· + (a + b).val) (congrArg Subtype.val h)
      change (a + b).val + c.val + (a + b).val = 0 + (a + b).val at h'
      rwa [zero_add, add_comm (a + b).val c.val, pauliVec_add_cancel_right] at h'
    simp [hcab, hne]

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
  simp [Fintype.card_congr (unitStabilizerLabelEquivSigma n),
    fun L : LagrangianSubspace n =>
      (card_compatibleSign L.isLagrangian.1).trans (by rw [L.isLagrangian.2]),
    card_lagrangianSubspace, lagrangianCount, mul_comm]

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
    smul_eq_mul, Finset.sum_eq_single q]
  · rw [Matrix.smul_mul, hermPauliOp_mul_self, Matrix.trace_smul, smul_eq_mul,
      ← hermPauliOp_zero, trace_hermPauliOp, ite_eq_left rfl, ← mul_assoc,
      mul_comm ((2 ^ n : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  · intro p _ hpq
    have hne : p + q ≠ 0 := fun h0 => hpq <| by
      simpa only [add_assoc, pauliVec_add_self, add_zero, zero_add] using congrArg (· + q) h0
    rw [Matrix.smul_mul, hermPauliOp_mul, smul_smul, Matrix.trace_smul, trace_hermPauliOp,
      ite_eq_right hne, smul_zero]
  · exact fun hm => absurd (Finset.mem_univ q) hm

/-- Distinct stabilizer labels yield distinct rank-1 stabilizer projectors
([KuengGross2015], arXiv:1510.02767v1, Theorem 3, pp. 5–6). -/
theorem stabilizerProjector_injective {n : ℕ} :
    Function.Injective (@stabilizerProjector n) := by
  intro L₁ L₂ hP
  have hcoeff (q : PauliVec n) : stabilizerCoeff L₁ q = stabilizerCoeff L₂ q := by
    rw [← trace_stabilizerProjector_mul_hermPauliOp L₁ q, hP,
      trace_stabilizerProjector_mul_hermPauliOp L₂ q]
  have hmem (L : UnitStabilizerLabel n) (q : PauliVec n) :
      q ∈ L.lagrangian.carrier ↔ stabilizerCoeff L q ≠ 0 := by
    by_cases hq : q ∈ L.lagrangian.carrier
    · cases hb : L.sign.bit ⟨q, hq⟩ <;> simp [stabilizerCoeff_of_mem L hq, hq, hb]
    · simp [stabilizerCoeff_of_notMem L hq, hq]
  cases L₁ with | mk S₁ χ₁ =>
  cases L₂ with | mk S₂ χ₂ =>
  obtain rfl : S₁ = S₂ := LagrangianSubspace.ext (SetLike.ext fun q => by
    rw [hmem ⟨S₁, χ₁⟩, hcoeff q, ← hmem ⟨S₂, χ₂⟩])
  congr 1
  ext ⟨q, hq⟩
  have h := hcoeff q
  rw [stabilizerCoeff_of_mem ⟨S₁, χ₁⟩ hq, stabilizerCoeff_of_mem ⟨S₁, χ₂⟩ hq] at h
  cases h1 : χ₁.bit ⟨q, hq⟩ <;> cases h2 : χ₂.bit ⟨q, hq⟩ <;> simp_all <;> norm_num at h

/-- Every `stabilizerProjector L` is Hermitian. -/
theorem stabilizerProjector_isHermitian {n : ℕ} (L : UnitStabilizerLabel n) :
    (stabilizerProjector L).IsHermitian := by
  rw [Matrix.IsHermitian, stabilizerProjector, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [star_inv₀, star_pow, Complex.star_def, map_ofNat]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [Matrix.conjTranspose_smul, (hermPauliOp_isHermitian p).eq]
  by_cases hp : p ∈ L.lagrangian.carrier <;>
    simp [stabilizerCoeff_of_mem, stabilizerCoeff_of_notMem, hp]

/-- Every `stabilizerProjector L` has trace `1`. -/
theorem trace_stabilizerProjector {n : ℕ} (L : UnitStabilizerLabel n) :
    (stabilizerProjector L).trace = 1 := by
  simpa [stabilizerCoeff_of_mem L L.lagrangian.carrier.zero_mem,
    show (⟨0, L.lagrangian.carrier.zero_mem⟩ : L.lagrangian.carrier) = 0 from rfl] using
    trace_stabilizerProjector_mul_hermPauliOp L 0

/-- Eigen-equation on the stabilizer projector:
`hermPauliOp p * P_L = (-1)^{χ(p)} • P_L` for all `p ∈ L.lagrangian.carrier`
([KuengGross2015], arXiv:1510.02767v1, Theorem 3, p. 5). -/
theorem hermPauliOp_mul_stabilizerProjector {n : ℕ} (L : UnitStabilizerLabel n)
    {p : PauliVec n} (hp : p ∈ L.lagrangian.carrier) :
    hermPauliOp p * stabilizerProjector L =
      (signVal (L.sign.bit ⟨p, hp⟩) : ℂ) • stabilizerProjector L := by
  rw [stabilizerProjector, Matrix.mul_smul, Matrix.mul_sum, smul_smul, mul_comm, ← smul_smul]
  refine congrArg _ ?_
  have hterm (q : PauliVec n) : hermPauliOp p * (stabilizerCoeff L q • hermPauliOp q) =
      (signVal (L.sign.bit ⟨p, hp⟩) : ℂ) • (stabilizerCoeff L (p + q) • hermPauliOp (p + q)) := by
    rw [Matrix.mul_smul, hermPauliOp_mul, smul_smul, smul_smul]
    congr 1
    by_cases hq : q ∈ L.lagrangian.carrier
    · have hpq := L.lagrangian.carrier.add_mem hp hq
      have hc := L.sign.mul_compat ⟨p, hp⟩ ⟨q, hq⟩
      rw [stabilizerCoeff_of_mem L hq, stabilizerCoeff_of_mem L hpq]
      rcases pauliMulPhase_eq_one_or_neg_one (L.lagrangian.isLagrangian.1 hp q hq) with hβ | hβ <;>
        cases hb : L.sign.bit ⟨p, hp⟩ <;> simp_all [neg_eq_iff_eq_neg]
    · rw [stabilizerCoeff_of_notMem L hq,
        stabilizerCoeff_of_notMem L (hq ∘ (L.lagrangian.carrier.add_mem_iff_right hp).mp),
        zero_mul, mul_zero]
  simp_rw [hterm, ← Finset.smul_sum]
  exact congrArg _ (Equiv.sum_comp (Equiv.addLeft p) fun q => stabilizerCoeff L q • hermPauliOp q)

open scoped Classical in
/-- Every `stabilizerProjector L` is idempotent: `P_L * P_L = P_L`. -/
theorem stabilizerProjector_mul_self {n : ℕ} (L : UnitStabilizerLabel n) :
    stabilizerProjector L * stabilizerProjector L = stabilizerProjector L := by
  nth_rw 1 [stabilizerProjector]
  rw [Matrix.smul_mul, Matrix.sum_mul]
  have hterm (p : PauliVec n) : (stabilizerCoeff L p • hermPauliOp p) * stabilizerProjector L =
      if p ∈ L.lagrangian.carrier then stabilizerProjector L else 0 := by
    split_ifs with hp
    · rw [Matrix.smul_mul, hermPauliOp_mul_stabilizerProjector L hp, smul_smul,
        stabilizerCoeff_of_mem L hp]
      cases L.sign.bit ⟨p, hp⟩ <;> simp
    · simp [stabilizerCoeff_of_notMem L hp]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_mem_submodule,
    L.lagrangian.isLagrangian.2, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow,
    Nat.cast_ofNat, inv_mul_cancel₀ (by positivity : (2 ^ n : ℂ) ≠ 0), one_smul]

private lemma diag_re_eq_sum_norm_sq {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}
    (hH : P.IsHermitian) (hidem : P * P = P) (x : ι) :
    (P x x).re = ∑ y : ι, ‖P y x‖ ^ 2 := by
  have hxx : P x x = ∑ y : ι, (‖P y x‖ ^ 2 : ℂ) := by
    conv_lhs => rw [← hidem, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← congrFun (congrFun hH.eq x) y, Matrix.conjTranspose_apply, Complex.star_def, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp [hxx, ← Complex.ofReal_pow]

private theorem exists_stabilizerProjector_diag_pos {n : ℕ} (L : UnitStabilizerLabel n) :
    ∃ x : Fin n → Bool, 0 < (stabilizerProjector L x x).re := by
  by_contra hall
  push Not at hall
  have htr : (∑ x : Fin n → Bool, (stabilizerProjector L x x).re) = 1 := by
    simpa [Matrix.trace] using congrArg Complex.re (trace_stabilizerProjector L)
  linarith [Finset.sum_nonpos (s := Finset.univ) fun x _ => hall x]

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
  have hpos := Classical.choose_spec (exists_stabilizerProjector_diag_pos L)
  have hsq : ‖stabilizerVec L‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (y : Fin n → Bool) : ‖(stabilizerVec L).ofLp y‖ ^ 2 =
        ‖stabilizerProjector L y x₀‖ ^ 2 / (stabilizerProjector L x₀ x₀).re := by
      simp [stabilizerVec, x₀, div_pow, Real.sq_sqrt hpos.le]
    simp_rw [hterm, ← Finset.sum_div,
      ← diag_re_eq_sum_norm_sq (stabilizerProjector_isHermitian L)
        (stabilizerProjector_mul_self L) x₀]
    exact div_self hpos.ne'
  nlinarith [norm_nonneg (stabilizerVec L)]

private lemma pureState_eq_of_rankOne_projector {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hidem : P * P = P) (htr : P.trace = 1)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (habs : P * pureState ψ = pureState ψ) :
    pureState ψ = P := by
  set Q := P - pureState ψ
  have hψH := (posSemidef_pureState ψ).isHermitian
  have hQH : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hH.eq, hψH.eq]
  have habsR : pureState ψ * P = pureState ψ := by
    simpa only [Matrix.conjTranspose_mul, hH.eq, hψH.eq] using congrArg Matrix.conjTranspose habs
  have hQidem : Q * Q = Q := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hidem, habs, habsR,
      pureState_mul_self_of_norm_eq_one ψ hψ]
    abel
  have hsum0 : (∑ x : ι, ∑ y : ι, ‖Q y x‖ ^ 2) = 0 := by
    simp_rw [← diag_re_eq_sum_norm_sq hQH hQidem, ← Complex.re_sum]
    have hQtr : Q.trace = 0 := by
      rw [Matrix.trace_sub, htr, (isDensityMatrix_pureState hψ).trace_eq_one, sub_self]
    simpa [Matrix.trace] using congrArg Complex.re hQtr
  exact (sub_eq_zero.mp <| Matrix.ext fun y x => norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp
        hsum0 x (Finset.mem_univ _)) y (Finset.mem_univ _)).symm

/-- The outer product `pureState (stabilizerVec L)` equals `stabilizerProjector L`. -/
theorem pureState_stabilizerVec {n : ℕ} (L : UnitStabilizerLabel n) :
    pureState (stabilizerVec L) = stabilizerProjector L := by
  set x₀ := Classical.choose (exists_stabilizerProjector_diag_pos L)
  refine pureState_eq_of_rankOne_projector (stabilizerProjector_isHermitian L)
    (stabilizerProjector_mul_self L) (trace_stabilizerProjector L) (norm_stabilizerVec L) ?_
  ext y z
  simp only [Matrix.mul_apply, pureState_apply, stabilizerVec]
  have hmul := congrFun (congrFun (stabilizerProjector_mul_self L) y) x₀
  rw [Matrix.mul_apply] at hmul
  rw [show (∑ w, stabilizerProjector L y w * ((stabilizerProjector L w x₀ / _) * star _)) =
      (∑ w, stabilizerProjector L y w * stabilizerProjector L w x₀) * (_⁻¹ * star _) by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring, hmul]
  ring

/-- Distinct stabilizer labels yield distinct pure stabilizer states up to global phase. -/
theorem pureState_stabilizerVec_injective {n : ℕ} :
    Function.Injective (fun L : UnitStabilizerLabel n => pureState (stabilizerVec L)) :=
  fun _ _ h => stabilizerProjector_injective (by simpa only [pureState_stabilizerVec] using h)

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
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, stabilizerVec]
  rw [← mul_div_assoc, ← hcol, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The unsigned stabilizer subspace of `stabilizerVec L` (in the sense of `StabilizerNullity`)
is exactly `L.lagrangian.carrier`. -/
theorem stabilizerSubspace_stabilizerVec {n : ℕ} (L : UnitStabilizerLabel n) :
    stabilizerSubspace (stabilizerVec L) = L.lagrangian.carrier := by
  have hne : stabilizerVec L ≠ 0 := fun h0 => by
    have := norm_stabilizerVec L
    simp [h0] at this
  have hle : L.lagrangian.carrier ≤ stabilizerSubspace (stabilizerVec L) := fun p hp =>
    (mem_stabilizerSubspace_iff hne p).mpr ⟨L.sign.bit ⟨p, hp⟩, by
      rw [hermPauliOp_mulVec_stabilizerVec L hp]
      cases L.sign.bit ⟨p, hp⟩ <;> simp⟩
  exact (Submodule.eq_of_le_of_finrank_eq hle <| le_antisymm (Submodule.finrank_mono hle) <|
    L.lagrangian.isLagrangian.2.symm ▸ finrank_stabilizerSubspace_le (stabilizerVec L)).symm

/-- Every stabilizer state `stabilizerVec L` has stabilizer nullity `0`. -/
theorem stabilizerNullity_stabilizerVec {n : ℕ} (L : UnitStabilizerLabel n) :
    stabilizerNullity (stabilizerVec L) = 0 := by
  rw [stabilizerNullity, stabilizerSubspace_stabilizerVec, L.lagrangian.isLagrangian.2,
    Nat.sub_self]

/-! ### Section 4: Pauli expansion of `∑_{π ∈ S_3} permOperator 3 π` and Kueng–Gross 3-design -/

private def tensor3 {ι : Type*} (A B C : Matrix ι ι ℂ) :
    Matrix (Fin 3 → ι) (Fin 3 → ι) ℂ :=
  Matrix.of fun i j => A (i 0) (j 0) * B (i 1) (j 1) * C (i 2) (j 2)

private lemma hermPauliOp_mul_entry_eq {n : ℕ} (p : PauliVec n) (x y u v : Fin n → Bool) :
    hermPauliOp p x y * hermPauliOp p u v =
      if y = x + (toZModSpace (Fin n)).symm p.fst ∧ v = u + (toZModSpace (Fin n)).symm p.fst then
        (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ x) : ℂ) *
          (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ v) : ℂ)
      else 0 := by
  have hxy : x = y + (toZModSpace (Fin n)).symm p.1 ↔ y = x + (toZModSpace (Fin n)).symm p.1 :=
    ⟨fun h => by rw [h, add_assoc, BitString.add_self, add_zero],
     fun h => by rw [h, add_assoc, BitString.add_self, add_zero]⟩
  rw [congrFun (congrFun (hermPauliOp_isHermitian p).eq.symm x) y, hermPauliOp, ← pauliString,
    Matrix.conjTranspose_smul, Matrix.smul_apply, Matrix.smul_apply,
    conjTranspose_pauliString_apply, pauliString_apply, smul_eq_mul, smul_eq_mul, star_pow,
    Complex.star_def, Complex.conj_I]
  simp only [hxy]
  split_ifs <;> simp_all [mul_mul_mul_comm, ← mul_pow]

private lemma sum_hermPauliOp_mul_entry {n : ℕ} (x y u v : Fin n → Bool) :
    (∑ p : PauliVec n, hermPauliOp p x y * hermPauliOp p u v) =
      if x = v ∧ y = u then (2 ^ n : ℂ) else 0 := by
  let e : (Fin n → Bool) × (Fin n → Bool) ≃ PauliVec n :=
    (toZModSpace (Fin n)).toEquiv.prodCongr (toZModSpace (Fin n)).toEquiv
  have horth : (∑ b : Fin n → Bool, (signVal (b ⬝ᵥ x) : ℂ) * signVal (b ⬝ᵥ v)) =
      if x = v then (2 ^ n : ℂ) else 0 := by
    simpa [dotProduct_comm x, dotProduct_comm v, apply_ite Complex.ofReal] using
      congrArg Complex.ofReal (sum_signVal_dotProduct_mul_signVal_dotProduct x v)
  have hxa (a : Fin n → Bool) : y = x + a ↔ a = x + y :=
    ⟨fun h => by rw [h, ← add_assoc, BitString.add_self, zero_add],
     fun h => by rw [h, ← add_assoc, BitString.add_self, zero_add]⟩
  have hcond : (v = u + (x + y) ∧ x = v) ↔ (x = v ∧ y = u) :=
    ⟨fun ⟨h, rfl⟩ => ⟨rfl, by
        have h' := congrArg (· + (x + y)) h
        rwa [← add_assoc x, BitString.add_self, zero_add, add_assoc u, BitString.add_self,
          add_zero] at h'⟩,
     fun ⟨rfl, rfl⟩ => ⟨by rw [add_comm x y, ← add_assoc, BitString.add_self, zero_add], rfl⟩⟩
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
    exact if_congr (π.forall_congr_right.symm.trans (by simp)) rfl rfl
  · exact fun k _ hk => by
      simp [permOperator_apply, show ¬ ∀ r, i r = k (π r) from fun h =>
        hk (funext fun r => by simpa only [Equiv.apply_symm_apply] using (h (π.symm r)).symm)]
  · exact fun h => absurd (Finset.mem_univ _) h

private lemma tensor3_mul {ι : Type*} [Fintype ι] (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix ι ι ℂ) :
    tensor3 A₁ B₁ C₁ * tensor3 A₂ B₂ C₂ = tensor3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  ext i j
  let f : Fin 3 → ι → ℂ := ![fun x => A₁ (i 0) x * A₂ x (j 0),
    fun x => B₁ (i 1) x * B₂ x (j 1), fun x => C₁ (i 2) x * C₂ x (j 2)]
  have h := Fintype.prod_sum f
  simp only [Fin.prod_univ_three, f, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  simp only [Matrix.mul_apply, tensor3, Matrix.of_apply, h]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma permOperator_one_eq_tensor3 (n : ℕ) :
    permOperator (ι := Fin n → Bool) 3 1 =
      tensor3 (hermPauliOp 0) (hermPauliOp 0) (hermPauliOp 0) := by
  ext i j
  simp only [permOperator_apply, Equiv.Perm.coe_one, id_eq, tensor3, Matrix.of_apply,
    hermPauliOp_zero, Matrix.one_apply, Fin.forall_fin_succ, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
  split_ifs <;> simp_all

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
  have hswap (σ : Equiv.Perm (Fin 3)) (a b c : Fin 3)
      (hσ : σ a = b ∧ σ b = a ∧ σ c = c ∧ ∀ r : Fin 3, r = a ∨ r = b ∨ r = c)
      (M : PauliVec n → Matrix (Fin 3 → Fin n → Bool) (Fin 3 → Fin n → Bool) ℂ)
      (hM : ∀ p i j, M p i j = hermPauliOp p (i a) (j a) * hermPauliOp p (i b) (j b) *
        (if i c = j c then (1 : ℂ) else 0)) :
      permOperator (ι := Fin n → Bool) 3 σ = ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliVec n, M p := by
    ext i j
    have hiff : (∀ r : Fin 3, i r = j (σ r)) ↔ i a = j b ∧ i b = j a ∧ i c = j c :=
      ⟨fun h => ⟨(h a).trans (congrArg j hσ.1), (h b).trans (congrArg j hσ.2.1),
          (h c).trans (congrArg j hσ.2.2.1)⟩,
       fun ⟨ha, hb, hc⟩ r => by
         rcases hσ.2.2.2 r with rfl | rfl | rfl <;> simp [hσ.1, hσ.2.1, hσ.2.2.1, ha, hb, hc]⟩
    simp only [permOperator_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hiff, hM,
      ← Finset.sum_mul, sum_hermPauliOp_mul_entry]
    by_cases h0 : i a = j b <;> by_cases h1 : i b = j a <;> by_cases h2 : i c = j c <;>
      simp [h0, h1, h2, eq_comm (a := j a) (b := i b)]
  refine ⟨hswap _ 0 1 2 (by decide) _ fun _ _ _ => by simp [tensor3, Matrix.one_apply],
          hswap _ 0 2 1 (by decide) _ fun _ _ _ => by
            simp only [tensor3, Matrix.of_apply, hermPauliOp_zero, Matrix.one_apply]; ring,
          hswap _ 1 2 0 (by decide) _ fun _ _ _ => by
            simp only [tensor3, Matrix.of_apply, hermPauliOp_zero, Matrix.one_apply]; ring⟩

private lemma permOperator_cycles_sum_eq_pauli (n : ℕ) :
    permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 1 * Equiv.swap 1 2) +
        permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 2 * Equiv.swap 1 2) =
      ∑ a : PauliVec n, ∑ b : PauliVec n,
        (if pauliSymp a b = 0 then (2 * ((2 ^ (2 * n) : ℂ)⁻¹)) * pauliMulPhase a b else 0) •
          tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b)) := by
  rcases permOperator_swaps_eq_pauli n with ⟨_, h02, h12⟩
  rw [show Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 2 by decide]
  simp_rw [← permOperator_mul, h02, h12, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.sum_mul, Matrix.mul_sum, tensor3_mul, hermPauliOp_zero, Matrix.mul_one, Matrix.one_mul]
  rw [Finset.sum_comm (f := fun b a => tensor3 (hermPauliOp a) (hermPauliOp b) _), ← smul_add]
  simp_rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, Matrix.add_apply, tensor3, Matrix.of_apply, smul_eq_mul, two_mul,
    pow_add, mul_inv, hermPauliOp_mul, add_comm b a, pauliMulPhase_comm b a, pauliSymp_comm b a]
  split_ifs <;> ring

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
  · rw [ite_eq_left hc, ite_eq_left hc]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hab : a = b <;>
      simp [ha, hb, hab]
  · simp [hc, show a ≠ 0 from fun h => hc (h ▸ pauliSymp_zero_left b),
      show b ≠ 0 from fun h => hc (h ▸ pauliSymp_zero_right a),
      show a ≠ b from fun h => hc (h ▸ pauliSymp_self a)]

private lemma stabilizerProjector_tensorPow_three {n : ℕ} (L : UnitStabilizerLabel n) :
    matrixTensorPow 3 (stabilizerProjector L) =
      ((2 ^ (3 * n) : ℂ)⁻¹) • ∑ a : PauliVec n, ∑ b : PauliVec n, ∑ c : PauliVec n,
        (stabilizerCoeff L a * stabilizerCoeff L b * stabilizerCoeff L c) •
          tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp c) := by
  ext i j
  simp only [matrixTensorPow_apply, Fin.prod_univ_three, tensor3, Matrix.of_apply,
    stabilizerProjector, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    show 3 * n = n + n + n by omega, pow_add, mul_inv]
  rw [show ∀ a b c d e f : ℂ, a * b * (c * d) * (e * f) = a * c * e * (b * (d * f)) from
    fun _ _ _ _ _ _ => by ring]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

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
        · simpa [stabilizerCoeff_of_mem ⟨S, _⟩, ha, hb, hc, S.isLagrangian.2, Subtype.ext_iff] using
            sum_compatibleSign_triple S.isLagrangian.1 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
        · simp [stabilizerCoeff_of_notMem ⟨S, _⟩ hc,
            show c ≠ a + b from fun h => hc (h ▸ S.carrier.add_mem ha hb)]
      · simp [stabilizerCoeff_of_notMem ⟨S, _⟩ hb, hb]
    · simp [stabilizerCoeff_of_notMem ⟨S, _⟩ ha, ha]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (CompatibleSign S.carrier))),
    ← Finset.sum_smul, hinner]
  simp [ite_smul]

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
  simp_rw [stabilizerProjector_tensorPow_three, smul_smul, ← Finset.smul_sum]
  rw [← (unitStabilizerLabelEquivSigma n).symm.sum_comp, Fintype.sum_sigma]
  simp_rw [unitStabilizerLabelEquivSigma, Equiv.coe_fn_symm_mk, sum_sign_stabilizerCoeff_triple]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_smul, smul_smul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    stabilizerStates_card, ← lagrangianCount]
  congr 1
  push_cast
  field_simp [show (2 ^ n : ℂ) ≠ 0 by positivity]

private lemma lagrangianCount_ratio_one {n : ℕ} (hn : 1 ≤ n) :
    (lagrangianCount (n - 1) : ℂ) / (lagrangianCount n : ℂ) = ((2 ^ n : ℂ) + 1)⁻¹ := by
  have hrec : (lagrangianCount n : ℂ) = lagrangianCount (n - 1) * ((2 ^ n : ℂ) + 1) := by
    exact_mod_cast (Nat.sub_add_cancel hn ▸ lagrangianCount_succ (n - 1))
  rw [hrec]
  field_simp [Nat.cast_ne_zero.mpr (lagrangianCount_pos (n - 1)).ne',
    show (2 ^ n : ℂ) + 1 ≠ 0 by positivity]

private lemma lagrangianCount_ratio_two {n : ℕ} (hn : 2 ≤ n) :
    (lagrangianCount (n - 2) : ℂ) / (lagrangianCount n : ℂ) =
      2 / (((2 ^ n : ℂ) + 1) * ((2 ^ n : ℂ) + 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, lagrangianCount_succ (m + 1), lagrangianCount_succ m]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (lagrangianCount_pos m).ne',
    show (2 : ℂ) ^ (m + 1) + 1 ≠ 0 by positivity, show (2 : ℂ) ^ (m + 2) + 1 ≠ 0 by positivity,
    show (2 : ℂ) ^ (m + 2) + 2 ≠ 0 by positivity]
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
  rw [show ((Nat.ascFactorial (Fintype.card (Fin n → Bool)) 3 : ℕ) : ℂ) =
      (2 ^ n : ℂ) * ((2 ^ n : ℂ) + 1) * ((2 ^ n : ℂ) + 2) by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.ascFactorial_succ,
      Nat.ascFactorial_zero, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
    ring]
  by_cases hc : pauliSymp a b = 0
  · rw [ite_eq_left hc, card_lagrangian_containing_pair a b hc, pow_mul', pow_mul']
    have hcases := finrank_span_pair_cases a b
    have hle := isotropic_finrank_le _ (isIsotropic_span_pair hc)
    have hne : (2 ^ n : ℂ) ≠ 0 ∧ (2 ^ n : ℂ) + 1 ≠ 0 ∧ (2 ^ n : ℂ) + 2 ≠ 0 :=
      ⟨by positivity, by positivity, by positivity⟩
    by_cases h0 : a = 0 ∧ b = 0
    · rw [hcases.1 h0, Nat.sub_zero,
        div_self (Nat.cast_ne_zero.mpr (lagrangianCount_pos n).ne')]
      simp only [h0.1, h0.2, and_self, ↓reduceIte]
      field_simp [hne.1, hne.2.1, hne.2.2]
      ring
    · by_cases h1 : (a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = a)
      · rw [hcases.2.1 h1, lagrangianCount_ratio_one (hcases.2.1 h1 ▸ hle)]
        rcases h1 with ⟨ha, rfl⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩ <;>
          simp only [*, eq_comm, false_and, and_false, ↓reduceIte, zero_add, add_zero] <;>
          field_simp [hne.1, hne.2.1, hne.2.2]
      · have h2 : a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by tauto
        rw [hcases.2.2 h2, lagrangianCount_ratio_two (hcases.2.2 h2 ▸ hle)]
        simp only [h2.1, h2.2.1, h2.2.2, false_and, ↓reduceIte, zero_add]
        field_simp [hne.1, hne.2.1, hne.2.2]
  · rw [ite_eq_right hc,
      Finset.filter_eq_empty_iff.mpr fun S _ h => hc (S.isLagrangian.1 h.1 b h.2)]
    simp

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
  rw [stabilizer_thirdMoment_pauli_expansion, sum_permOperator_three_eq_pauli]
  simp_rw [Finset.smul_sum, smul_smul, lagrangian_coeff_eq_perm_coeff]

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
