/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.OperatorBound
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.SymSubspace
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Basic
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bosonic Second-Quantization Fock Space and Momentum Hopping Operators

This module formalizes the fixed-particle-number bosonic Fock space `ℋ_boson^{(ℓ)} = Sym^ℓ(ℂ^X)`
and its second-quantized creation, annihilation, number, and momentum hopping operators following
[Bostanci, Haferkamp, Nirkhe, and Zhandry][BostanciHaferkampNirkheZhandry2026], Sections 6 and 9.

We reuse the canonical multiset basis `Sym X ℓ` and orthonormal symmetric-subspace isometry
`Cslib.Quantum.symIsometry ℓ X` from `CslibFrontier.Foundations.Quantum.SymSubspace`, the `n`-qubit
Hadamard transform `Cslib.Quantum.hadamardN n` from
`CslibFrontier.Foundations.Quantum.HadamardTransform`, single-register operators
`TableRegister.tableOp`, and tensor-product operators `PurifiedOracle.prodOp`:

* **Occupation counts and second quantization:** `fockOcc s x` counts the bosons in mode `x`,
  `annihilateOp ℓ x` is the graded bosonic annihilation matrix, and `hopOp ℓ a b` implements
  `a†_a a_b` on `Sym X ℓ`.
* **Momentum basis and initial state:** `fockHadamard n ℓ` is the Hermitian involutive unitary
  `(symIsometry ℓ _)ᴴ * prodOp (fun _ => hadamardN n) * symIsometry ℓ _` mapping between the
  position and momentum Fock bases. It maps the `0`-momentum condensate `zeroModeSym n ℓ` to
  `initBosonState n ℓ`, the exact purification of a uniformly random multiset of `ℓ` strings in
  `{0, 1}^n`.
* **Hopping operators and `γ_y^{(S)}`:** conjugating `singleHop n ℓ y * singleHop n ℓ y` (`G̃_y^2`)
  by `fockHadamard n ℓ` yields the position-basis diagonal operator `gammaWeight s y`
  ([BostanciHaferkampNirkheZhandry2026], Section 9.3).
* **Quasi-even condensate projectors:** `conProj`, `qeProj`, `qeEqProj`, `qeGeProj`, and `qecProj`
  are pairwise commuting diagonal projectors in the momentum Fock basis
  ([BostanciHaferkampNirkheZhandry2026], Definition 8.1).

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, M. Zhandry, *Separating QMA from QCMA with a Classical
  Oracle*][BostanciHaferkampNirkheZhandry2026], Sections 6, 8, and 9
-/

public section

namespace Cslib.Quantum.CompressedOracle.SecondQuantization

open Finset Matrix Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
  Cslib.BitString
open scoped BigOperators InnerProductSpace ComplexOrder

/-! ### Bosonic occupation counts and fiber ratio -/

section Occupation

variable {X : Type*}

/-- Number of bosons occupying mode `x` in the `ℓ`-boson Fock configuration `s : Sym X ℓ`. -/
@[expose] def fockOcc [DecidableEq X] {ℓ : ℕ} (s : Sym X ℓ) (x : X) : ℕ :=
  (s : Multiset X).count x

@[simp, scoped grind =]
theorem fockOcc_cons [DecidableEq X] {ℓ : ℕ} (a : X) (s : Sym X ℓ) (x : X) :
    fockOcc (a ::ₛ s) x = fockOcc s x + if a = x then 1 else 0 := by
  simp only [fockOcc, Sym.coe_cons, Multiset.count_cons, eq_comm (a := x)]

@[simp, scoped grind =]
theorem fockOcc_replicate [DecidableEq X] (ℓ : ℕ) (a x : X) :
    fockOcc (Sym.replicate ℓ a) x = if x = a then ℓ else 0 := by
  simp only [fockOcc, Sym.coe_replicate, Multiset.count_replicate, eq_comm (a := a)]

theorem fockOcc_pos_iff_mem [DecidableEq X] {ℓ : ℕ} {s : Sym X ℓ} {x : X} :
    0 < fockOcc s x ↔ x ∈ s := by
  simp only [fockOcc, Multiset.count_pos, Sym.mem_coe]

theorem fockOcc_eq_zero_iff_notMem [DecidableEq X] {ℓ : ℕ} {s : Sym X ℓ} {x : X} :
    fockOcc s x = 0 ↔ x ∉ s := by
  simp only [fockOcc, Multiset.count_eq_zero, Sym.mem_coe]

@[simp, scoped grind =]
theorem fockOcc_erase [DecidableEq X] {ℓ : ℕ} {s : Sym X (ℓ + 1)} {a : X} (h : a ∈ s) (x : X) :
    fockOcc (s.erase a h) x = fockOcc s x - if a = x then 1 else 0 := by
  have hcons := fockOcc_cons a (s.erase a h) x
  rw [Sym.cons_erase h] at hcons
  omega

/-- Erasing a mode `a ∈ s` decreases its occupation count by `1`. -/
theorem fockOcc_erase_add_one [DecidableEq X] {ℓ : ℕ} {s : Sym X (ℓ + 1)} {a : X} (h : a ∈ s) :
    fockOcc (s.erase a h) a + 1 = fockOcc s a := by
  have := fockOcc_pos_iff_mem.mpr h
  rw [fockOcc_erase h]
  simp only [↓reduceIte]
  omega

theorem sum_fockOcc [Fintype X] [DecidableEq X] {ℓ : ℕ} (s : Sym X ℓ) :
    ∑ x : X, fockOcc s x = ℓ := by
  trans (s : Multiset X).card
  · rw [← Multiset.toFinset_sum_count_eq (s : Multiset X)]
    exact (Finset.sum_subset (subset_univ _) fun x _ hx =>
      Multiset.count_eq_zero.mpr (by simpa using hx)).symm
  · exact Sym.card_coe

theorem fockOcc_le [DecidableEq X] {ℓ : ℕ} (s : Sym X ℓ) (x : X) :
    fockOcc s x ≤ ℓ := by
  simpa only [fockOcc, Sym.card_coe] using Multiset.count_le_card x (s : Multiset X)

/-- The number of tuple positions equal to `x` equals `fockOcc (tupleToSym u) x`. -/
theorem card_filter_eq_fockOcc [DecidableEq X] {ℓ : ℕ} (u : Fin ℓ → X) (x : X) :
    (univ.filter fun i : Fin ℓ => u i = x).card = fockOcc (tupleToSym u) x := by
  rw [fockOcc, tupleToSym, Sym.coe_mk, Multiset.count_map]
  change (univ.filter fun i : Fin ℓ => u i = x).val.card = _
  rw [Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

/-- Sum of `f (u i)` over tuple coordinates equals the occupation-weighted sum over modes. -/
theorem sum_tuple_eq_sum_fockOcc [Fintype X] [DecidableEq X] {M : Type*} [AddCommMonoid M]
    {ℓ : ℕ} (u : Fin ℓ → X) (f : X → M) :
    ∑ i : Fin ℓ, f (u i) = ∑ x : X, fockOcc (tupleToSym u) x • f x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := u) (fun _ _ => mem_univ _) (fun i => f (u i))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], Finset.sum_const,
    card_filter_eq_fockOcc]

theorem tupleToSym_insertNth {ℓ : ℕ} (i : Fin (ℓ + 1)) (x : X) (v : Fin ℓ → X) :
    tupleToSym (i.insertNth x v) = x ::ₛ tupleToSym v := by
  apply Sym.coe_injective
  change (univ : Finset (Fin (ℓ + 1))).val.map (i.insertNth x v) =
    x ::ₘ (univ : Finset (Fin ℓ)).val.map v
  rw [← Finset.insert_erase (mem_univ i), Finset.insert_val_of_notMem (notMem_erase i univ),
    Multiset.map_cons, Fin.insertNth_apply_same (α := fun _ => X)]
  congr 1
  have h2 : univ.erase i = univ.map (Fin.succAboveEmb i) := by
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_map, true_and, Fin.succAboveEmb_apply]
    exact ⟨fun hj => by obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj; exact ⟨k, hk⟩,
      by rintro ⟨k, rfl⟩; exact Fin.succAbove_ne i k⟩
  rw [h2, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun k _ => by
    simp only [Function.comp_apply, Fin.succAboveEmb_apply,
      Fin.insertNth_apply_succAbove (α := fun _ => X)]

/-- Double-counting fiber ratio for inserting a boson into mode `x`:
`|symFiber (x ::ₛ s)| * (fockOcc s x + 1) = (ℓ + 1) * |symFiber s|`. -/
private theorem card_symFiber_cons_mul [Fintype X] [DecidableEq X] {ℓ : ℕ} (x : X) (s : Sym X ℓ) :
    (symFiber (x ::ₛ s)).card * (fockOcc s x + 1) = (ℓ + 1) * (symFiber s).card := by
  have hcard1 : ((symFiber (x ::ₛ s) ×ˢ univ).filter fun p : (Fin (ℓ + 1) → X) × Fin (ℓ + 1) =>
      p.1 p.2 = x).card = (symFiber (x ::ₛ s)).card * (fockOcc s x + 1) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    have hinner : ∀ u ∈ symFiber (x ::ₛ s),
        (∑ i : Fin (ℓ + 1), if u i = x then 1 else 0) = fockOcc s x + 1 := fun u hu => by
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, card_filter_eq_fockOcc,
        mem_symFiber.mp hu]
      simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hbij : (univ ×ˢ symFiber s : Finset (Fin (ℓ + 1) × (Fin ℓ → X))).card =
      ((symFiber (x ::ₛ s) ×ˢ univ).filter fun p : (Fin (ℓ + 1) → X) × Fin (ℓ + 1) =>
        p.1 p.2 = x).card := by
    refine Finset.card_bij (fun p _ => (p.1.insertNth x p.2, p.1))
      (fun ⟨i, v⟩ hp => mem_filter.mpr ⟨mem_product.mpr ⟨mem_symFiber.mpr (by
          rw [tupleToSym_insertNth, mem_symFiber.mp (mem_product.mp hp).2]), mem_univ i⟩,
        Fin.insertNth_apply_same (α := fun _ => X) i x v⟩)
      (fun ⟨i₁, v₁⟩ _ ⟨i₂, v₂⟩ _ heq => by
        obtain rfl : i₁ = i₂ := congrArg Prod.snd heq
        refine Prod.ext rfl (funext fun k => ?_)
        simpa only [Fin.insertNth_apply_succAbove (α := fun _ => X)] using
          congrFun (congrArg Prod.fst heq) (i₁.succAbove k))
      (fun ⟨u, i⟩ hp => by
        obtain ⟨hp', hui⟩ := mem_filter.mp hp
        have hu := (mem_product.mp hp').1
        have hins : i.insertNth x (i.removeNth u) = u := by
          rw [← hui, Fin.insertNth_self_removeNth]
        exact ⟨(i, i.removeNth u), mem_product.mpr ⟨mem_univ i, mem_symFiber.mpr <|
          (Sym.cons_inj_right x _ _).mp (by
            rw [← tupleToSym_insertNth i x (i.removeNth u), hins, mem_symFiber.mp hu])⟩,
          Prod.ext hins rfl⟩)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hcard1] at hbij
  exact hbij.symm

end Occupation

/-! ### Graded creation, annihilation, and one-body operators -/

section SecondQuantOps

variable {X : Type*}

/-- Bosonic **creation operator** `a†_x : ℂ^{Sym X ℓ} → ℂ^{Sym X (ℓ + 1)}`, sending
`|s⟩ ↦ √(n_x(s) + 1) |x ::ₛ s⟩`. -/
private noncomputable def createOp [DecidableEq X] (ℓ : ℕ) (x : X) :
    Matrix (Sym X (ℓ + 1)) (Sym X ℓ) ℂ :=
  fun t s => if t = x ::ₛ s then (Real.sqrt ((fockOcc s x + 1 : ℕ) : ℝ) : ℂ) else 0

/-- Bosonic **annihilation operator** `a_x = (a†_x)ᴴ : ℂ^{Sym X (ℓ + 1)} → ℂ^{Sym X ℓ}`. -/
noncomputable def annihilateOp [DecidableEq X] (ℓ : ℕ) (x : X) :
    Matrix (Sym X ℓ) (Sym X (ℓ + 1)) ℂ :=
  (createOp ℓ x)ᴴ

private theorem createOp_apply [DecidableEq X] (ℓ : ℕ) (x : X) (t : Sym X (ℓ + 1)) (s : Sym X ℓ) :
    createOp ℓ x t s = if t = x ::ₛ s then (Real.sqrt ((fockOcc s x + 1 : ℕ) : ℝ) : ℂ) else 0 :=
  rfl

@[simp, scoped grind =]
theorem annihilateOp_apply [DecidableEq X] (ℓ : ℕ) (x : X) (s : Sym X ℓ) (t : Sym X (ℓ + 1)) :
    annihilateOp ℓ x s t =
      if t = x ::ₛ s then (Real.sqrt ((fockOcc s x + 1 : ℕ) : ℝ) : ℂ) else 0 := by
  simp only [annihilateOp, conjTranspose_apply, createOp_apply, apply_ite star, star_zero,
    Complex.star_def, Complex.conj_ofReal]

private theorem createOp_conjTranspose [DecidableEq X] (ℓ : ℕ) (x : X) :
    (createOp ℓ x)ᴴ = annihilateOp ℓ x :=
  rfl

private theorem symFiber_card_pos [Fintype X] [DecidableEq X] {ℓ : ℕ} (s : Sym X ℓ) :
    (0 : ℝ) < (symFiber s).card :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr (symFiber_nonempty s))

private theorem fockOcc_erase_add_one_ite [DecidableEq X] {ℓ : ℕ} {s : Sym X (ℓ + 1)}
    {a b : X} (hb : b ∈ s) :
    fockOcc (s.erase b hb) a + 1 = fockOcc s a + if a = b then 0 else 1 := by
  by_cases hab : a = b
  · subst hab
    rw [fockOcc_erase_add_one hb]
    simp
  · rw [fockOcc_erase hb, ite_eq_right (Ne.symm hab), ite_eq_right hab, Nat.sub_zero]

private theorem createOp_mul_annihilateOp_apply [Fintype X] [DecidableEq X] (ℓ : ℕ) (a b : X)
    (t s : Sym X (ℓ + 1)) :
    (createOp ℓ a * annihilateOp ℓ b) t s =
      if b ∈ s ∧ (t : Multiset X) = a ::ₘ ((s : Multiset X).erase b) then
        (Real.sqrt (((fockOcc s a + if a = b then 0 else 1) * fockOcc s b : ℕ) : ℝ) : ℂ)
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hb : b ∈ s
  · rw [Finset.sum_eq_single (s.erase b hb)]
    · simp only [createOp_apply, annihilateOp_apply, Sym.cons_erase hb, ↓reduceIte]
      have heq_iff :
          t = a ::ₛ s.erase b hb ↔ (t : Multiset X) = a ::ₘ ((s : Multiset X).erase b) := by
        rw [← Sym.coe_inj, Sym.coe_cons, Sym.coe_erase]
      by_cases ht : t = a ::ₛ s.erase b hb
      · rw [ite_eq_left ht, ite_eq_left ⟨hb, heq_iff.mp ht⟩, ← Complex.ofReal_mul,
          ← Real.sqrt_mul (by positivity), ← Nat.cast_mul, fockOcc_erase_add_one_ite hb,
          fockOcc_erase_add_one hb]
      · rw [ite_eq_right ht, zero_mul, ite_eq_right (fun h => ht (heq_iff.mpr h.2))]
    · intro s' _ hs'
      have hne : s ≠ b ::ₛ s' := fun h => hs' (Sym.coe_injective (by
        rw [Sym.coe_erase, h, Sym.coe_cons, Multiset.erase_cons_head])).symm
      simp [annihilateOp_apply, hne]
    · simp
  · rw [ite_eq_right (fun h => hb h.1)]
    exact Finset.sum_eq_zero fun s' _ => by
      have hne : s ≠ b ::ₛ s' := fun h => hb (h ▸ Sym.mem_cons_self b s')
      simp [annihilateOp_apply, hne]

/-- Mode-hopping operator `a†_a a_b` on the `ℓ`-boson space `Sym X ℓ` (`0` when `ℓ = 0`). -/
noncomputable def hopOp [Fintype X] [DecidableEq X] :
    (ℓ : ℕ) → X → X → Matrix (Sym X ℓ) (Sym X ℓ) ℂ
  | 0, _, _ => 0
  | m + 1, a, b => createOp m a * annihilateOp m b

theorem hopOp_conjTranspose [Fintype X] [DecidableEq X] (ℓ : ℕ) (a b : X) :
    (hopOp ℓ a b)ᴴ = hopOp ℓ b a := by
  cases ℓ with
  | zero => simp [hopOp]
  | succ m => simp [hopOp, conjTranspose_mul, annihilateOp]

/-- Entrywise formula for `hopOp ℓ a b` on `Sym X ℓ`. -/
theorem hopOp_apply [Fintype X] [DecidableEq X] (ℓ : ℕ) (a b : X) (t s : Sym X ℓ) :
    hopOp ℓ a b t s =
      if b ∈ s ∧ (t : Multiset X) = a ::ₘ ((s : Multiset X).erase b) then
        (Real.sqrt (((fockOcc s a + if a = b then 0 else 1) * fockOcc s b : ℕ) : ℝ) : ℂ)
      else 0 := by
  cases ℓ with
  | zero =>
    have hb : b ∉ s := by rw [Sym.eq_nil_of_card_zero s]; simp
    simp [hopOp, hb]
  | succ m => exact createOp_mul_annihilateOp_apply m a b t s

/-- Bosonic **number operator** `n_x = a†_x a_x` on `Sym X ℓ`. -/
private noncomputable def numOp [Fintype X] [DecidableEq X] (ℓ : ℕ) (x : X) :
    Matrix (Sym X ℓ) (Sym X ℓ) ℂ :=
  hopOp ℓ x x

private theorem numOp_eq_diagonal [Fintype X] [DecidableEq X] (ℓ : ℕ) (x : X) :
    numOp ℓ x = diagonal fun s : Sym X ℓ => (fockOcc s x : ℂ) := by
  ext t s
  rw [numOp, hopOp_apply, diagonal_apply]
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte, add_zero]
    by_cases hx : x ∈ t
    · have hcond : x ∈ t ∧ (t : Multiset X) = x ::ₘ ((t : Multiset X).erase x) :=
        ⟨hx, (Multiset.cons_erase (Sym.mem_coe.mpr hx)).symm⟩
      rw [ite_eq_left hcond, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _),
        Complex.ofReal_natCast]
    · rw [ite_eq_right (fun h => hx h.1), fockOcc_eq_zero_iff_notMem.mpr hx, Nat.cast_zero]
  · simp only [hts, ↓reduceIte]
    refine ite_eq_right fun ⟨hx, hm⟩ => hts (Sym.coe_injective ?_)
    rw [hm, Multiset.cons_erase (Sym.mem_coe.mpr hx)]

/-- One-body second-quantized operator `dΓ(M) = ∑_{a, b} M_{a, b} a†_a a_b` on `Sym X ℓ`. -/
private noncomputable def secondQuant [Fintype X] [DecidableEq X] (ℓ : ℕ) (M : Matrix X X ℂ) :
    Matrix (Sym X ℓ) (Sym X ℓ) ℂ :=
  ∑ a : X, ∑ b : X, M a b • hopOp ℓ a b

/-- First-quantized one-body sum `∑_{i : Fin ℓ} M^{(i)}` on `(Fin ℓ → X)` via `tableOp`. -/
private noncomputable def oneBodyTensor [DecidableEq X] (ℓ : ℕ) (M : Matrix X X ℂ) :
    Matrix (Fin ℓ → X) (Fin ℓ → X) ℂ :=
  ∑ i : Fin ℓ, tableOp (W := fun _ : Fin ℓ => X) i M

private theorem update_eq_iff_forall_ne {α β : Type*} [DecidableEq α]
    (u v : α → β) (i : α) :
    Function.update u i (v i) = v ↔ ∀ j, j ≠ i → u j = v j := by
  constructor
  · intro h j hj; simpa [Function.update_of_ne hj] using congrFun h j
  · intro h; funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, h j hj]

private theorem symIsometry_conjTranspose_mul_symProj [Fintype X] [DecidableEq X] (ℓ : ℕ) :
    (symIsometry ℓ X)ᴴ * symProj ℓ X = (symIsometry ℓ X)ᴴ := by
  rw [← symIsometry_mul_conjTranspose, ← Matrix.mul_assoc,
    symIsometry_conjTranspose_mul, Matrix.one_mul]

private theorem symProj_mul_symIsometry [Fintype X] [DecidableEq X] (ℓ : ℕ) :
    symProj ℓ X * symIsometry ℓ X = symIsometry ℓ X := by
  rw [← symIsometry_mul_conjTranspose, Matrix.mul_assoc,
    symIsometry_conjTranspose_mul, Matrix.mul_one]

private theorem prodOp_comm_symProj [Fintype X] [DecidableEq X] (ℓ : ℕ) (A : Matrix X X ℂ) :
    symProj ℓ X * prodOp (fun _ : Fin ℓ => A) = prodOp (fun _ : Fin ℓ => A) * symProj ℓ X := by
  ext u v
  simp only [Matrix.mul_apply, symProj_apply]
  simp_rw [mul_assoc, mul_left_comm (prodOp (fun _ : Fin ℓ => A) u _) ((Nat.factorial ℓ : ℂ)⁻¹)]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  have hfib {g : Equiv.Perm (Fin ℓ) → Fin ℓ → X} (F : (Fin ℓ → X) → ℂ) :
      ∑ w : Fin ℓ → X, ((univ.filter fun π : Equiv.Perm (Fin ℓ) => g π = w).card : ℂ) * F w =
        ∑ π : Equiv.Perm (Fin ℓ), F (g π) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ => mem_univ _) (fun π => F (g π))]
    exact Finset.sum_congr rfl fun w _ => by
      rw [Finset.sum_congr rfl fun π hπ => by rw [(mem_filter.mp hπ).2], Finset.sum_const,
        nsmul_eq_mul]
  have hR_filt (w : Fin ℓ → X) :
      (univ.filter fun π : Equiv.Perm (Fin ℓ) => w ∘ π = v) =
        (univ.filter fun π : Equiv.Perm (Fin ℓ) => v ∘ (π⁻¹ : Equiv.Perm (Fin ℓ)) = w) := by
    ext π
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => funext fun i => by rw [← h]; exact congrArg w (Equiv.apply_symm_apply π i),
      fun h => funext fun i => by rw [← h]; exact congrArg v (Equiv.symm_apply_apply π i)⟩
  have hL := hfib (g := fun π => u ∘ π) (fun w => prodOp (fun _ : Fin ℓ => A) w v)
  have hR : ∑ w : Fin ℓ → X, prodOp (fun _ : Fin ℓ => A) u w *
      ((univ.filter fun π : Equiv.Perm (Fin ℓ) => w ∘ π = v).card : ℂ) =
      ∑ π : Equiv.Perm (Fin ℓ),
        prodOp (fun _ : Fin ℓ => A) u (v ∘ (π⁻¹ : Equiv.Perm (Fin ℓ))) := by
    calc ∑ w : Fin ℓ → X, prodOp (fun _ : Fin ℓ => A) u w *
            ((univ.filter fun π : Equiv.Perm (Fin ℓ) => w ∘ π = v).card : ℂ)
        = ∑ w : Fin ℓ → X,
            ((univ.filter fun π : Equiv.Perm (Fin ℓ) =>
                v ∘ (π⁻¹ : Equiv.Perm (Fin ℓ)) = w).card : ℂ) *
              prodOp (fun _ : Fin ℓ => A) u w :=
          Finset.sum_congr rfl fun w _ => by rw [mul_comm, hR_filt]
      _ = _ := hfib (g := fun π => v ∘ (π⁻¹ : Equiv.Perm (Fin ℓ)))
          (fun w => prodOp (fun _ : Fin ℓ => A) u w)
  rw [hL, hR]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [prodOp_apply, Function.comp_apply]
  exact Fintype.prod_equiv π (fun i => A (u (π i)) (v i)) (fun j => A (u j) (v (π⁻¹ j)))
    fun i => by rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- Combinatorial count of single-hop index triples `(v, u, i)` mapping `s` to `t` via `(b ↦ a)`. -/
private theorem card_singleHop_triples [Fintype X] [DecidableEq X] {m : ℕ} (a b : X)
    (t s : Sym X (m + 1)) (hcond : b ∈ s ∧ (t : Multiset X) = a ::ₘ ((s : Multiset X).erase b)) :
    (Finset.univ.filter fun (⟨v, u, i⟩ : (Fin (m + 1) → X) × (Fin (m + 1) → X) × Fin (m + 1)) =>
      tupleToSym v = t ∧ tupleToSym u = s ∧
        (∀ j, j ≠ i → v j = u j) ∧ v i = a ∧ u i = b).card =
      (m + 1) * (symFiber (s.erase b hcond.1)).card := by
  set s' : Sym X m := s.erase b hcond.1
  have ht_eq : t = a ::ₛ s' :=
    Sym.coe_injective (by rw [Sym.coe_cons, Sym.coe_erase]; exact hcond.2)
  have hs_eq : s = b ::ₛ s' := (Sym.cons_erase hcond.1).symm
  have hbij :
      (univ ×ˢ symFiber s' : Finset (Fin (m + 1) × (Fin m → X))).card =
      (Finset.univ.filter fun (⟨v, u, i⟩ : (Fin (m + 1) → X) × (Fin (m + 1) → X) × Fin (m + 1)) =>
        tupleToSym v = t ∧ tupleToSym u = s ∧
          (∀ j, j ≠ i → v j = u j) ∧ v i = a ∧ u i = b).card := by
    refine Finset.card_bij
      (fun q _ => (q.1.insertNth a q.2, q.1.insertNth b q.2, q.1))
      (fun ⟨i, w⟩ hq => by
        have hw := mem_symFiber.mp (mem_product.mp hq).2
        refine mem_filter.mpr ⟨mem_univ _, by rw [tupleToSym_insertNth, hw, ht_eq],
          by rw [tupleToSym_insertNth, hw, hs_eq], fun j hj => by
            obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
            simp only [Fin.insertNth_apply_succAbove (α := fun _ => X)],
          Fin.insertNth_apply_same (α := fun _ => X) i a w,
          Fin.insertNth_apply_same (α := fun _ => X) i b w⟩)
      (fun ⟨i₁, w₁⟩ _ ⟨i₂, w₂⟩ _ heq => by
        obtain rfl : i₁ = i₂ := congrArg (fun p => p.2.2) heq
        refine Prod.ext rfl (funext fun k => ?_)
        simpa only [Fin.insertNth_apply_succAbove (α := fun _ => X)] using
          congrFun (congrArg Prod.fst heq) (i₁.succAbove k))
      (fun ⟨v, u, i⟩ hp => by
        obtain ⟨_, hvt, hus, hrest, hva, hub⟩ := mem_filter.mp hp
        have hw_eq : i.removeNth v = i.removeNth u := funext fun k =>
          hrest (i.succAbove k) (Fin.succAbove_ne i k)
        have hv_ins : i.insertNth a (i.removeNth u) = v := by
          rw [← hw_eq, ← hva, Fin.insertNth_self_removeNth]
        have hu_ins : i.insertNth b (i.removeNth u) = u := by
          rw [← hub, Fin.insertNth_self_removeNth]
        have hts' : tupleToSym (i.removeNth u) = s' :=
          (Sym.cons_inj_right b _ _).mp (by
            rw [← tupleToSym_insertNth i b (i.removeNth u), hu_ins, hus, hs_eq])
        exact ⟨(i, i.removeNth u), mem_product.mpr ⟨mem_univ i, mem_symFiber.mpr hts'⟩,
          Prod.ext hv_ins (Prod.ext hu_ins rfl)⟩)
  rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private theorem symIsometry_conj_oneBodyTensor_single_apply [Fintype X] [DecidableEq X] (m : ℕ)
    (a b : X) (t s : Sym X (m + 1)) :
    ((symIsometry (m + 1) X)ᴴ * oneBodyTensor (m + 1) (Matrix.single a b 1) *
      symIsometry (m + 1) X) t s =
    ((Real.sqrt ((symFiber t).card : ℝ) : ℂ))⁻¹ *
      ((Real.sqrt ((symFiber s).card : ℝ) : ℂ))⁻¹ *
      ((Finset.univ.filter fun (⟨v, u, i⟩ : (Fin (m + 1) → X) × (Fin (m + 1) → X) × Fin (m + 1)) =>
        tupleToSym v = t ∧ tupleToSym u = s ∧
          (∀ j, j ≠ i → v j = u j) ∧ v i = a ∧ u i = b).card : ℂ) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, symIsometry_apply, oneBodyTensor,
    Matrix.sum_apply, tableOp_apply, update_eq_iff_forall_ne]
  conv_rhs =>
    arg 2
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
      Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  simp_rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hvt : tupleToSym v = t <;> by_cases hus : tupleToSym u = s <;>
    by_cases hrest : ∀ j, j ≠ i → v j = u j <;>
    by_cases hva : v i = a <;> by_cases hub : u i = b <;>
    simp [hvt, hus, hrest, hva, hub, Ne.symm, mul_comm]

private theorem symIsometry_conj_oneBodyTensor_single [Fintype X] [DecidableEq X] (m : ℕ)
    (a b : X) :
    (symIsometry (m + 1) X)ᴴ * oneBodyTensor (m + 1) (Matrix.single a b 1) *
        symIsometry (m + 1) X = hopOp (m + 1) a b := by
  ext t s
  rw [symIsometry_conj_oneBodyTensor_single_apply, hopOp_apply]
  set P := Finset.univ.filter fun
      (⟨v, u, i⟩ : (Fin (m + 1) → X) × (Fin (m + 1) → X) × Fin (m + 1)) =>
    tupleToSym v = t ∧ tupleToSym u = s ∧
      (∀ j, j ≠ i → v j = u j) ∧ v i = a ∧ u i = b
  by_cases hcond : b ∈ s ∧ (t : Multiset X) = a ::ₘ ((s : Multiset X).erase b)
  · rw [ite_eq_left hcond]
    set s' : Sym X m := s.erase b hcond.1
    have ht_eq : t = a ::ₛ s' :=
      Sym.coe_injective (by rw [Sym.coe_cons, Sym.coe_erase]; exact hcond.2)
    have hPcard : P.card = (m + 1) * (symFiber s').card := card_singleHop_triples a b t s hcond
    have hft : ((symFiber t).card : ℝ) * ((fockOcc s' a + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((symFiber s').card : ℝ) := by
      exact_mod_cast (by simpa only [← ht_eq] using card_symFiber_cons_mul a s')
    have hfs : ((symFiber s).card : ℝ) * ((fockOcc s' b + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((symFiber s').card : ℝ) := by
      have hs_eq : b ::ₛ s' = s := Sym.cons_erase hcond.1
      exact_mod_cast (by simpa only [hs_eq] using card_symFiber_cons_mul b s')
    have hfpos_t := symFiber_card_pos t
    have hfpos_s := symFiber_card_pos s
    have hreal :
        (Real.sqrt ((symFiber t).card : ℝ))⁻¹ * (Real.sqrt ((symFiber s).card : ℝ))⁻¹ *
          ((P.card : ℕ) : ℝ) =
        Real.sqrt (((fockOcc s' a + 1) * (fockOcc s' b + 1) : ℕ) : ℝ) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [hPcard, mul_pow, mul_pow, inv_pow, inv_pow,
        Real.sq_sqrt hfpos_t.le, Real.sq_sqrt hfpos_s.le, Real.sq_sqrt (by positivity)]
      field_simp [hfpos_t.ne', hfpos_s.ne']
      push_cast at hft hfs ⊢
      linear_combination -(hft * ((symFiber s).card * (fockOcc s' b + 1)) +
        hfs * ((m + 1) * (symFiber s').card))
    rw [← fockOcc_erase_add_one_ite hcond.1, ← fockOcc_erase_add_one hcond.1]
    exact_mod_cast hreal
  · rw [ite_eq_right hcond]
    have hPempty : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨v, u, i⟩ hp => by
      obtain ⟨_, hvt, hus, hrest, hva, hub⟩ := mem_filter.mp hp
      have hw_eq : i.removeNth v = i.removeNth u := funext fun k =>
        hrest (i.succAbove k) (Fin.succAbove_ne i k)
      have h1 : t = a ::ₛ tupleToSym (i.removeNth u) := by
        rw [← hvt, ← hw_eq, ← tupleToSym_insertNth i a (i.removeNth v), ← hva,
          Fin.insertNth_self_removeNth]
      have h2 : s = b ::ₛ tupleToSym (i.removeNth u) := by
        rw [← hus, ← tupleToSym_insertNth i b (i.removeNth u), ← hub,
          Fin.insertNth_self_removeNth]
      exact hcond ⟨h2 ▸ Sym.mem_cons_self b _, by
        rw [h1, h2, Sym.coe_cons, Sym.coe_cons, Multiset.erase_cons_head]⟩
    rw [hPempty, Finset.card_empty, Nat.cast_zero, mul_zero]

private theorem symIsometry_conjTranspose_mul_oneBodyTensor_mul_symIsometry
    [Fintype X] [DecidableEq X] (ℓ : ℕ) (M : Matrix X X ℂ) :
    (symIsometry ℓ X)ᴴ * oneBodyTensor ℓ M * symIsometry ℓ X = secondQuant ℓ M := by
  cases ℓ with
  | zero =>
    have h0 : oneBodyTensor 0 M = 0 := by ext u v; simp [oneBodyTensor]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    ext t s; simp [secondQuant, hopOp]
  | succ m =>
    have hob : oneBodyTensor (m + 1) M =
        ∑ a : X, ∑ b : X, M a b • oneBodyTensor (m + 1) (Matrix.single a b 1) := by
      ext u v
      simp only [oneBodyTensor, Matrix.sum_apply, Matrix.smul_apply, tableOp_apply,
        update_eq_iff_forall_ne, smul_eq_mul, Finset.mul_sum]
      conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hrest : ∀ j, j ≠ i → u j = v j
      · simp_rw [ite_eq_left hrest]
        rw [Finset.sum_eq_single (u i) (fun a _ ha => Finset.sum_eq_zero fun _ _ => by simp [ha])
          (by simp), Finset.sum_eq_single (v i) (fun b _ hb => by simp [hb]) (by simp)]
        simp
      · simp [hrest]
    rw [hob, Matrix.mul_sum, Matrix.sum_mul, secondQuant]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by
      rw [Matrix.mul_smul, Matrix.smul_mul, symIsometry_conj_oneBodyTensor_single m a b]

private theorem secondQuant_diagonal [Fintype X] [DecidableEq X] (ℓ : ℕ) (d : X → ℂ) :
    secondQuant ℓ (diagonal d) = diagonal fun s : Sym X ℓ => ∑ x : X, (fockOcc s x : ℂ) * d x := by
  ext t s
  simp only [secondQuant, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply]
  have hinner (a : X) :
      ∑ b : X, (if a = b then d a else 0) * hopOp ℓ a b t s = d a * numOp ℓ a t s := by
    rw [Finset.sum_eq_single a]
    · simp [numOp]
    · intro b _ hba; simp [Ne.symm hba]
    · simp
  simp_rw [hinner, numOp_eq_diagonal, diagonal_apply]
  by_cases hts : t = s
  · subst hts; simp [mul_comm]
  · simp [hts]

private theorem prodOp_conj_oneBodyTensor [Fintype X] [DecidableEq X] (ℓ : ℕ)
    {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) (M : Matrix X X ℂ) :
    prodOp (fun _ : Fin ℓ => U) * oneBodyTensor ℓ M * prodOp (fun _ : Fin ℓ => Uᴴ) =
      oneBodyTensor ℓ (U * M * Uᴴ) := by
  have hU_mul : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  simp only [oneBodyTensor, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tableOp_eq_prodOp, tableOp_eq_prodOp, prodOp_mul, prodOp_mul]
  congr 1; funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj, hU_mul]

private theorem symTensor_conj_secondQuant [Fintype X] [DecidableEq X] (ℓ : ℕ) {U : Matrix X X ℂ}
    (hU : U ∈ unitaryGroup X ℂ) (M : Matrix X X ℂ) :
    ((symIsometry ℓ X)ᴴ * prodOp (fun _ : Fin ℓ => U) * symIsometry ℓ X) * secondQuant ℓ M *
      ((symIsometry ℓ X)ᴴ * prodOp (fun _ : Fin ℓ => Uᴴ) * symIsometry ℓ X) =
      secondQuant ℓ (U * M * Uᴴ) := by
  rw [← symIsometry_conjTranspose_mul_oneBodyTensor_mul_symIsometry,
    ← symIsometry_conjTranspose_mul_oneBodyTensor_mul_symIsometry,
    ← prodOp_conj_oneBodyTensor ℓ hU M]
  calc
    ((symIsometry ℓ X)ᴴ * prodOp (fun _ : Fin ℓ => U) * symIsometry ℓ X) *
      ((symIsometry ℓ X)ᴴ * oneBodyTensor ℓ M * symIsometry ℓ X) *
      ((symIsometry ℓ X)ᴴ * prodOp (fun _ : Fin ℓ => Uᴴ) * symIsometry ℓ X)
      = (symIsometry ℓ X)ᴴ *
          (prodOp (fun _ : Fin ℓ => U) * (symIsometry ℓ X * (symIsometry ℓ X)ᴴ)) *
          oneBodyTensor ℓ M *
          ((symIsometry ℓ X * (symIsometry ℓ X)ᴴ) * prodOp (fun _ : Fin ℓ => Uᴴ)) *
          symIsometry ℓ X := by simp only [Matrix.mul_assoc]
    _ = ((symIsometry ℓ X)ᴴ * symProj ℓ X) *
          (prodOp (fun _ : Fin ℓ => U) * oneBodyTensor ℓ M * prodOp (fun _ : Fin ℓ => Uᴴ)) *
          (symProj ℓ X * symIsometry ℓ X) := by
          rw [symIsometry_mul_conjTranspose, ← prodOp_comm_symProj ℓ U, prodOp_comm_symProj ℓ Uᴴ]
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [symIsometry_conjTranspose_mul_symProj, symProj_mul_symIsometry]

private noncomputable def symInsertOp [DecidableEq X] (ℓ : ℕ) (x : X) :
    Matrix (Fin (ℓ + 1) → X) (Fin ℓ → X) ℂ :=
  (((Real.sqrt ((ℓ + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
    ∑ i : Fin (ℓ + 1), Matrix.of fun u v => if u = i.insertNth x v then (1 : ℂ) else 0

private theorem symInsertOp_mul_symIsometry [Fintype X] [DecidableEq X] (ℓ : ℕ) (x : X) :
    symInsertOp ℓ x * symIsometry ℓ X = symIsometry (ℓ + 1) X * createOp ℓ x := by
  ext u s
  have hterm (i : Fin (ℓ + 1)) :
      ((Matrix.of fun (u' : Fin (ℓ + 1) → X) (v : Fin ℓ → X) =>
          if u' = i.insertNth x v then (1 : ℂ) else 0) * symIsometry ℓ X) u s =
      if u i = x ∧ tupleToSym (i.removeNth u) = s then
        (((Real.sqrt ((symFiber s).card : ℝ))⁻¹ : ℝ) : ℂ)
      else 0 := by
    rw [Matrix.mul_apply]
    by_cases hux : u i = x
    · rw [Finset.sum_eq_single (i.removeNth u)]
      · have hins : u = i.insertNth x (i.removeNth u) := by
          rw [← hux, Fin.insertNth_self_removeNth]
        rw [Matrix.of_apply, ite_eq_left hins, one_mul, symIsometry_apply]
        by_cases hrem : tupleToSym (i.removeNth u) = s <;> simp [hux, hrem]
      · intro v _ hv
        have hne : u ≠ i.insertNth x v := fun h => hv (funext fun k => by
          simpa [Fin.removeNth, Fin.insertNth_apply_succAbove (α := fun _ => X)] using
            (congrFun h (i.succAbove k)).symm)
        simp [Matrix.of_apply, hne]
      · simp
    · rw [ite_eq_right (fun h => hux h.1)]
      exact Finset.sum_eq_zero fun v _ => by
        have hne : u ≠ i.insertNth x v := fun h => hux (by
          simpa only [Fin.insertNth_apply_same (α := fun _ => X)] using congrFun h i)
        simp [Matrix.of_apply, hne]
  have hR : (symIsometry (ℓ + 1) X * createOp ℓ x) u s =
      if tupleToSym u = x ::ₛ s then
        (((Real.sqrt ((symFiber (x ::ₛ s)).card : ℝ))⁻¹ : ℝ) : ℂ) *
          (Real.sqrt ((fockOcc s x + 1 : ℕ) : ℝ) : ℂ)
      else 0 := by
    rw [Matrix.mul_apply,
      Finset.sum_eq_single (x ::ₛ s) (fun t _ ht => by simp [createOp_apply, ht]) (by simp)]
    simp only [symIsometry_apply, createOp_apply, ↓reduceIte, ite_mul, zero_mul]
    split_ifs <;> simp
  rw [symInsertOp, Matrix.smul_mul, Matrix.sum_mul, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, hR]
  simp_rw [hterm]
  by_cases hu : tupleToSym u = x ::ₛ s
  · rw [ite_eq_left hu]
    have heq (i : Fin (ℓ + 1)) : (u i = x ∧ tupleToSym (i.removeNth u) = s) ↔ u i = x :=
      ⟨And.left, fun hux => ⟨hux, (Sym.cons_inj_right x _ _).mp (by
        rw [← tupleToSym_insertNth i x (i.removeNth u), ← hux, Fin.insertNth_self_removeNth, hu,
          hux])⟩⟩
    simp_rw [heq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_eq_fockOcc, hu,
      fockOcc_cons, ite_eq_left rfl]
    have hpos1 : (0 : ℝ) < (ℓ + 1 : ℕ) := by positivity
    have hpos2 := symFiber_card_pos s
    have hpos3 := symFiber_card_pos (x ::ₛ s)
    have hreal :
        (Real.sqrt ((ℓ + 1 : ℕ) : ℝ))⁻¹ * (((fockOcc s x + 1 : ℕ) : ℝ) *
          (Real.sqrt ((symFiber s).card : ℝ))⁻¹) =
        (Real.sqrt ((symFiber (x ::ₛ s)).card : ℝ))⁻¹ *
          Real.sqrt ((fockOcc s x + 1 : ℕ) : ℝ) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow,
        Real.sq_sqrt hpos1.le, Real.sq_sqrt hpos2.le, Real.sq_sqrt hpos3.le,
        Real.sq_sqrt (by positivity)]
      have hratio : ((symFiber (x ::ₛ s)).card : ℝ) * ((fockOcc s x + 1 : ℕ) : ℝ) =
          ((ℓ + 1 : ℕ) : ℝ) * ((symFiber s).card : ℝ) := by
        exact_mod_cast card_symFiber_cons_mul x s
      field_simp [hpos1.ne', hpos2.ne', hpos3.ne']
      nlinarith
    exact_mod_cast hreal
  · rw [ite_eq_right hu]
    have hzero : ∀ i : Fin (ℓ + 1), ¬(u i = x ∧ tupleToSym (i.removeNth u) = s) := fun i h =>
      hu (by rw [← h.2, ← tupleToSym_insertNth i x (i.removeNth u), ← h.1,
        Fin.insertNth_self_removeNth])
    simp [hzero]

private theorem prodOp_mul_symInsertOp [Fintype X] [DecidableEq X] (ℓ : ℕ)
    {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) (x : X) :
    prodOp (fun _ : Fin (ℓ + 1) => U) * symInsertOp ℓ x * prodOp (fun _ : Fin ℓ => Uᴴ) =
      ∑ y : X, U y x • symInsertOp ℓ y := by
  have hU_mul : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  ext u v
  simp only [symInsertOp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp_rw [Matrix.of_apply, mul_left_comm (U _ x), ← Finset.mul_sum]
  congr 1
  have hR : ∑ y : X, U y x * ∑ i : Fin (ℓ + 1), (if u = i.insertNth y v then (1 : ℂ) else 0) =
      ∑ i : Fin (ℓ + 1), ∑ y : X, U y x * if u = i.insertNth y v then 1 else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  have h1 (w : Fin ℓ → X) :
      ((prodOp (fun _ : Fin (ℓ + 1) => U) *
        Matrix.of fun (u' : Fin (ℓ + 1) → X) (v' : Fin ℓ → X) =>
          if u' = i.insertNth x v' then (1 : ℂ) else 0) u w) =
      U (u i) x * ∏ k : Fin ℓ, U (u (i.succAbove k)) (w k) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (i.insertNth x w)
      (fun z _ hz => by simp [Matrix.of_apply, hz]) (by simp)]
    simp only [Matrix.of_apply, ↓reduceIte, mul_one, prodOp_apply,
      Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same (α := fun _ => X),
      Fin.insertNth_apply_succAbove (α := fun _ => X)]
  simp_rw [h1, prodOp_apply, mul_assoc, ← Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (f := fun (k : Fin ℓ) (a : X) => U (u (i.succAbove k)) a * Uᴴ a (v k))]
  have hprod : ∏ k : Fin ℓ, ∑ a : X, U (u (i.succAbove k)) a * Uᴴ a (v k) =
      if i.removeNth u = v then (1 : ℂ) else 0 := by
    have hterm (k : Fin ℓ) :
        ∑ a : X, U (u (i.succAbove k)) a * Uᴴ a (v k) =
          if u (i.succAbove k) = v k then 1 else 0 := by
      simpa only [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun hU_mul (u (i.succAbove k))) (v k)
    simp_rw [hterm, Finset.prod_boole]
    by_cases h : i.removeNth u = v
    · have h' : ∀ k ∈ (univ : Finset (Fin ℓ)), u (i.succAbove k) = v k := fun k _ => congrFun h k
      simp [h, h']
    · simp only [h, ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false, mem_univ,
        forall_true_left]
      exact fun hall => h (funext hall)
  rw [hprod, Finset.sum_eq_single (u i)]
  · by_cases hrem : i.removeNth u = v
    · rw [ite_eq_left hrem, ite_eq_left (by rw [← hrem, Fin.insertNth_self_removeNth])]
    · have hne : u ≠ i.insertNth (u i) v := fun h => hrem (funext fun k => by
        simpa [Fin.removeNth, Fin.insertNth_apply_succAbove (α := fun _ => X)] using
          congrFun h (i.succAbove k))
      rw [ite_eq_right hrem, ite_eq_right hne]
  · intro y _ hy
    have hne : u ≠ i.insertNth y v := fun h => hy (by
      simpa only [Fin.insertNth_apply_same (α := fun _ => X)] using (congrFun h i).symm)
    simp [hne]
  · simp

end SecondQuantOps

/-! ### Bosonic Hadamard transform, initial state, and momentum hopping operators -/

section MomentumBasis

variable (n ℓ : ℕ)

/-- The **bosonic Hadamard transform** `U_H^{(ℓ)} = Vᴴ H^{⊗ ℓ} V` mapping between the position
and momentum Fock bases on `Sym (BitString n) ℓ`. -/
noncomputable def fockHadamard :
    Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  (symIsometry ℓ (BitString n))ᴴ * prodOp (fun _ : Fin ℓ => hadamardN n) *
    symIsometry ℓ (BitString n)

theorem fockHadamard_isHermitian : (fockHadamard n ℓ).IsHermitian := by
  rw [Matrix.IsHermitian, fockHadamard, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_prodOp]
  simp only [(hadamardN_isHermitian n).eq, Matrix.mul_assoc]

theorem fockHadamard_mul_self : fockHadamard n ℓ * fockHadamard n ℓ = 1 := by
  rw [fockHadamard]
  calc
    (symIsometry ℓ (BitString n))ᴴ * prodOp (fun _ : Fin ℓ => hadamardN n) *
        symIsometry ℓ (BitString n) *
      ((symIsometry ℓ (BitString n))ᴴ * prodOp (fun _ : Fin ℓ => hadamardN n) *
        symIsometry ℓ (BitString n))
      = (symIsometry ℓ (BitString n))ᴴ *
          (prodOp (fun _ : Fin ℓ => hadamardN n) *
            (symIsometry ℓ (BitString n) * (symIsometry ℓ (BitString n))ᴴ)) *
          prodOp (fun _ : Fin ℓ => hadamardN n) * symIsometry ℓ (BitString n) := by
          simp only [Matrix.mul_assoc]
    _ = ((symIsometry ℓ (BitString n))ᴴ * symProj ℓ (BitString n)) *
          (prodOp (fun _ : Fin ℓ => hadamardN n) * prodOp (fun _ : Fin ℓ => hadamardN n)) *
          symIsometry ℓ (BitString n) := by
          rw [symIsometry_mul_conjTranspose, ← prodOp_comm_symProj]; simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [symIsometry_conjTranspose_mul_symProj, prodOp_mul]
          simp only [hadamardN_mul_self, prodOp_one, Matrix.mul_one, symIsometry_conjTranspose_mul]

/-- The `0`-momentum condensate Fock state `|ℓ, 0, …, 0⟩` with all `ℓ` bosons in mode `0^n`. -/
def zeroModeSym : Sym (BitString n) ℓ :=
  Sym.replicate ℓ (0 : BitString n)

/-- Initial bosonic state `|init_S⟩ = U_H |ℓ, 0, …, 0⟩` in the position Fock basis. -/
@[expose] noncomputable def initBosonState : EuclideanSpace ℂ (Sym (BitString n) ℓ) :=
  (fockHadamard n ℓ).toEuclideanLin (ket (zeroModeSym n ℓ))

/-- Position-basis amplitudes of `initBosonState`:
`⟨s | init_S⟩ = √(|symFiber s| / 2^{n ℓ})`, purifying the uniform distribution over `ℓ`-multisets
([BostanciHaferkampNirkheZhandry2026], Claim 9.1). -/
theorem initBosonState_apply (s : Sym (BitString n) ℓ) :
    (initBosonState n ℓ).ofLp s =
      (Real.sqrt (((symFiber s).card : ℝ) / ((2 : ℝ) ^ n) ^ ℓ) : ℂ) := by
  have hzero : symFiber (zeroModeSym n ℓ) = {fun _ => 0} := by
    ext u
    simp only [mem_symFiber, mem_singleton, zeroModeSym, Sym.eq_replicate]
    exact ⟨fun h => funext fun i => h (u i) (by
        rw [← Sym.mem_coe]
        exact Multiset.mem_map_of_mem u (Finset.mem_val.mpr (mem_univ i))),
      fun h x hx => by
        rw [← Sym.mem_coe] at hx
        simp only [tupleToSym, Sym.coe_mk, Multiset.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        simp [h]⟩
  have hket : (initBosonState n ℓ).ofLp s = fockHadamard n ℓ s (zeroModeSym n ℓ) := by
    simp only [initBosonState, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct,
      ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
  rw [hket, fockHadamard, Matrix.mul_apply, Finset.sum_eq_single (fun _ => 0)]
  · have h0 : tupleToSym (fun _ : Fin ℓ => (0 : BitString n)) = zeroModeSym n ℓ := by
      rw [← mem_symFiber, hzero, mem_singleton]
    have hH0 (u : Fin ℓ → BitString n) :
        prodOp (fun _ : Fin ℓ => hadamardN n) u (fun _ => 0) =
          (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) ^ ℓ := by
      have hdot (x : BitString n) : x ⬝ᵥ (0 : BitString n) = false := by rw [dotProduct_zero]; rfl
      simp only [prodOp_apply, hadamardN_apply, hdot, signVal_false,
        Complex.ofReal_one, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hfilt : (univ.filter fun u : Fin ℓ → BitString n => tupleToSym u = s) = symFiber s :=
      Finset.ext fun _ => by simp [mem_symFiber]
    rw [symIsometry_apply, ite_eq_left h0, hzero, card_singleton]
    simp only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one, mul_one,
      Matrix.mul_apply, conjTranspose_apply, symIsometry_apply, hH0, apply_ite star, star_zero,
      ite_mul, zero_mul]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
    have hfpos := symFiber_card_pos s
    have hreal :
        ((symFiber s).card : ℝ) *
          ((Real.sqrt ((symFiber s).card : ℝ))⁻¹ * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹) ^ ℓ) =
        Real.sqrt (((symFiber s).card : ℝ) / ((2 : ℝ) ^ n) ^ ℓ) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hfpos.le, Real.sq_sqrt (by positivity),
        ← pow_mul, mul_comm ℓ 2, pow_mul, inv_pow, Real.sq_sqrt (by positivity)]
      field_simp [hfpos.ne']
      rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
    simpa only [star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast] using
      congrArg ((↑) : ℝ → ℂ) hreal
  · intro v _ hv
    have hne : tupleToSym v ≠ zeroModeSym n ℓ := fun h =>
      hv (mem_singleton.mp (hzero ▸ mem_symFiber.mpr h))
    simp [symIsometry_apply, hne]
  · simp

/-- The XOR bit-shift permutation matrix `(X_y)_{a, b} = δ_{a, b ⊕ y}` on `BitString n`. -/
private def xorShiftMatrix (y : BitString n) : Matrix (BitString n) (BitString n) ℂ :=
  fun a b => if a = b + y then 1 else 0

/-- The Fourier character diagonal matrix `(Z_y)_{a, b} = δ_{a, b} (-1)^{a · y}` on
`BitString n`. -/
private noncomputable def phaseSignMatrix (y : BitString n) :
    Matrix (BitString n) (BitString n) ℂ :=
  diagonal fun a => (signVal (a ⬝ᵥ y) : ℂ)

private theorem hadamardN_mul_phaseSignMatrix_mul_hadamardN (y : BitString n) :
    hadamardN n * phaseSignMatrix n y * hadamardN n = xorShiftMatrix n y := by
  ext a b
  rw [Matrix.mul_apply, xorShiftMatrix]
  simp_rw [phaseSignMatrix, Matrix.mul_diagonal, hadamardN_apply]
  have hsum :
      ∑ z : BitString n,
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * (signVal (a ⬝ᵥ z) : ℂ) *
          (signVal (z ⬝ᵥ y) : ℂ) *
          ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * (signVal (z ⬝ᵥ b) : ℂ)) =
      ((((2 : ℝ) ^ n)⁻¹ *
        ∑ z : BitString n, signVal (a ⬝ᵥ z) * signVal ((b + y) ⬝ᵥ z) : ℝ) : ℂ) := by
    have hinv : ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ =
        ((2 : ℝ) ^ n)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hsign (z : BitString n) :
        signVal (z ⬝ᵥ y) * signVal (z ⬝ᵥ b) = signVal ((b + y) ⬝ᵥ z) := by
      rw [add_dotProduct, dotProduct_comm b z, dotProduct_comm y z, mul_comm,
        Bool.add_eq_xor, signVal_xor]
    rw [← hinv]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [← hsign z]; push_cast; ring
  rw [hsum, sum_signVal_dotProduct_mul_signVal_dotProduct, Fintype.card_fin]
  split_ifs with hab
  · rw [inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  · rw [mul_zero, Complex.ofReal_zero]

/-- **Single `y`-momentum hopping operator** `G̃_y = ℓ^{-1/2} ∑_x a†_{x ⊕ y} a_x`
([BostanciHaferkampNirkheZhandry2026], Eq. (2848)). -/
noncomputable def singleHop (y : BitString n) :
    Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) • secondQuant ℓ (xorShiftMatrix n y)

/-- Real spectral weight `γ_y^{(S)} = (1 / ℓ) (∑_{s ∈ S} (-1)^{s · y})^2 ≥ 0`
([BostanciHaferkampNirkheZhandry2026], Eq. (1825)). -/
@[expose] noncomputable def gammaWeight (s : Sym (BitString n) ℓ) (y : BitString n) : ℝ :=
  if ℓ = 0 then 0
  else ((ℓ : ℝ)⁻¹) * (∑ x : BitString n, (fockOcc s x : ℝ) * signVal (x ⬝ᵥ y)) ^ 2

theorem gammaWeight_nonneg (s : Sym (BitString n) ℓ) (y : BitString n) :
    0 ≤ gammaWeight n ℓ s y := by
  unfold gammaWeight
  split_ifs
  · exact le_rfl
  · positivity

private theorem gammaWeight_zero_mode (hℓ : 0 < ℓ) (s : Sym (BitString n) ℓ) :
    gammaWeight n ℓ s 0 = ℓ := by
  unfold gammaWeight
  rw [ite_eq_right hℓ.ne']
  have hsum : ∑ x : BitString n, (fockOcc s x : ℝ) * signVal (x ⬝ᵥ 0) = ℓ := by
    have hdot (x : BitString n) : x ⬝ᵥ (0 : BitString n) = false := by
      rw [dotProduct_zero]; rfl
    simp only [hdot, signVal_false, mul_one, ← Nat.cast_sum, sum_fockOcc]
  rw [hsum, sq, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem singleHop_eq_sum (y : BitString n) :
    singleHop n ℓ y =
      (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ x : BitString n, hopOp ℓ (x + y) x := by
  rw [singleHop, secondQuant]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (b + y)]
  · simp [xorShiftMatrix]
  · intro a _ hab; simp [xorShiftMatrix, hab]
  · simp

private theorem singleHop_isHermitian (y : BitString n) : (singleHop n ℓ y).IsHermitian := by
  rw [Matrix.IsHermitian, singleHop_eq_sum, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, conjTranspose_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight y) _ _ fun x => by
    simp only [hopOp_conjTranspose, Equiv.coe_addRight, Cslib.BitString.add_cancel_right]

private theorem fockHadamard_mul_singleHop_mul_fockHadamard (y : BitString n) :
    fockHadamard n ℓ * singleHop n ℓ y * fockHadamard n ℓ =
      diagonal fun s : Sym (BitString n) ℓ =>
        ((((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) *
          ∑ x : BitString n, (fockOcc s x : ℝ) * signVal (x ⬝ᵥ y) : ℝ) : ℂ) := by
  have h1 := symTensor_conj_secondQuant ℓ (hadamardN_mem_unitaryGroup n) (xorShiftMatrix n y)
  have hH_conj : (hadamardN n)ᴴ = hadamardN n := (hadamardN_isHermitian n).eq
  rw [hH_conj] at h1
  have hHX : hadamardN n * xorShiftMatrix n y * hadamardN n = phaseSignMatrix n y := by
    rw [← hadamardN_mul_phaseSignMatrix_mul_hadamardN n y]
    calc hadamardN n * (hadamardN n * phaseSignMatrix n y * hadamardN n) * hadamardN n
        = (hadamardN n * hadamardN n) * phaseSignMatrix n y * (hadamardN n * hadamardN n) := by
          simp only [Matrix.mul_assoc]
      _ = phaseSignMatrix n y := by rw [hadamardN_mul_self, Matrix.one_mul, Matrix.mul_one]
  rw [hHX] at h1
  have h1' : fockHadamard n ℓ * secondQuant ℓ (xorShiftMatrix n y) * fockHadamard n ℓ =
      secondQuant ℓ (phaseSignMatrix n y) := h1
  rw [singleHop, Matrix.mul_smul, Matrix.smul_mul, h1', phaseSignMatrix, secondQuant_diagonal]
  ext t s
  simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  split_ifs
  · push_cast; rw [Finset.mul_sum]
  · rw [mul_zero]

private theorem fockHadamard_mul_singleHop_sq_mul_fockHadamard (hℓ : 0 < ℓ) (y : BitString n) :
    fockHadamard n ℓ * (singleHop n ℓ y * singleHop n ℓ y) * fockHadamard n ℓ =
      diagonal fun s : Sym (BitString n) ℓ => (gammaWeight n ℓ s y : ℂ) := by
  calc
    fockHadamard n ℓ * (singleHop n ℓ y * singleHop n ℓ y) * fockHadamard n ℓ
      = (fockHadamard n ℓ * singleHop n ℓ y * fockHadamard n ℓ) *
          (fockHadamard n ℓ * singleHop n ℓ y * fockHadamard n ℓ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (fockHadamard n ℓ) (fockHadamard n ℓ),
            fockHadamard_mul_self, Matrix.one_mul]
    _ = diagonal fun s : Sym (BitString n) ℓ => (gammaWeight n ℓ s y : ℂ) := by
          rw [fockHadamard_mul_singleHop_mul_fockHadamard, diagonal_mul_diagonal]
          congr 1
          funext s
          rw [gammaWeight, ite_eq_right hℓ.ne', ← Complex.ofReal_mul]
          congr 1
          rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg ℓ), ← sq]

/-- `G̃_y^2` is positive semidefinite for all `y`. -/
theorem posSemidef_singleHop_sq (y : BitString n) :
    (singleHop n ℓ y * singleHop n ℓ y).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (singleHop n ℓ y)
  rwa [(singleHop_isHermitian n ℓ y).eq] at h

/-- **Lemma 9.2 (Single hopping twice applies `γ_y^{(S)}`)**: for `ℓ ≥ 1`, `G̃_y^2` equals the
`fockHadamard`-conjugate of the diagonal `gammaWeight` matrix
([BostanciHaferkampNirkheZhandry2026], Lemma 9.2). -/
theorem singleHop_sq_eq_fockHadamard_conj (hℓ : 0 < ℓ) (y : BitString n) :
    singleHop n ℓ y * singleHop n ℓ y =
      fockHadamard n ℓ * (diagonal fun s => (gammaWeight n ℓ s y : ℂ)) * fockHadamard n ℓ := by
  rw [← fockHadamard_mul_singleHop_sq_mul_fockHadamard n ℓ hℓ y]
  calc singleHop n ℓ y * singleHop n ℓ y
      = (fockHadamard n ℓ * fockHadamard n ℓ) * (singleHop n ℓ y * singleHop n ℓ y) *
          (fockHadamard n ℓ * fockHadamard n ℓ) := by
        rw [fockHadamard_mul_self, Matrix.one_mul, Matrix.mul_one]
    _ = fockHadamard n ℓ *
          (fockHadamard n ℓ * (singleHop n ℓ y * singleHop n ℓ y) * fockHadamard n ℓ) *
          fockHadamard n ℓ := by simp only [Matrix.mul_assoc]

/-- For `y = 0`, `G̃_0^2 = ℓ • 1` when `ℓ ≥ 1`. -/
theorem singleHop_sq_zero (hℓ : 0 < ℓ) :
    singleHop n ℓ 0 * singleHop n ℓ 0 = (ℓ : ℂ) • 1 := by
  rw [singleHop_sq_eq_fockHadamard_conj n ℓ hℓ 0]
  have hdiag : (diagonal fun s : Sym (BitString n) ℓ => (gammaWeight n ℓ s 0 : ℂ)) =
      (ℓ : ℂ) • 1 := by
    ext t s
    simp only [diagonal_apply, gammaWeight_zero_mode n ℓ hℓ, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, fockHadamard_mul_self]

private theorem fockHadamard_mul_createOp_mul_fockHadamard (x : BitString n) :
    fockHadamard n (ℓ + 1) * createOp ℓ x * fockHadamard n ℓ =
      ∑ y : BitString n, hadamardN n y x • createOp ℓ y := by
  have hconj :
      prodOp (fun _ : Fin (ℓ + 1) => hadamardN n) * symInsertOp ℓ x *
          prodOp (fun _ : Fin ℓ => hadamardN n) =
        ∑ y : BitString n, hadamardN n y x • symInsertOp ℓ y := by
    simpa only [(hadamardN_isHermitian n).eq] using
      prodOp_mul_symInsertOp ℓ (hadamardN_mem_unitaryGroup n) x
  calc
    fockHadamard n (ℓ + 1) * createOp ℓ x * fockHadamard n ℓ
      = (symIsometry (ℓ + 1) (BitString n))ᴴ * prodOp (fun _ : Fin (ℓ + 1) => hadamardN n) *
          (symIsometry (ℓ + 1) (BitString n) * createOp ℓ x) *
          (symIsometry ℓ (BitString n))ᴴ * prodOp (fun _ : Fin ℓ => hadamardN n) *
          symIsometry ℓ (BitString n) := by simp only [fockHadamard, Matrix.mul_assoc]
    _ = (symIsometry (ℓ + 1) (BitString n))ᴴ *
          (prodOp (fun _ : Fin (ℓ + 1) => hadamardN n) * symInsertOp ℓ x *
            prodOp (fun _ : Fin ℓ => hadamardN n)) *
          (symProj ℓ (BitString n) * symIsometry ℓ (BitString n)) := by
          rw [← symInsertOp_mul_symIsometry]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (symIsometry ℓ (BitString n)) (symIsometry ℓ (BitString n))ᴴ,
            symIsometry_mul_conjTranspose,
            ← Matrix.mul_assoc (symProj ℓ (BitString n)) (prodOp (fun _ : Fin ℓ => hadamardN n)),
            prodOp_comm_symProj]
          simp only [Matrix.mul_assoc]
    _ = (symIsometry (ℓ + 1) (BitString n))ᴴ *
          (∑ y : BitString n, hadamardN n y x • symInsertOp ℓ y) *
          symIsometry ℓ (BitString n) := by rw [hconj, symProj_mul_symIsometry]
    _ = ∑ y : BitString n, hadamardN n y x • createOp ℓ y := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
              symInsertOp_mul_symIsometry, ← Matrix.mul_assoc,
              symIsometry_conjTranspose_mul, Matrix.one_mul]

/-- Hadamard transformation of annihilation operators:
`U_H^{(ℓ)} a_x U_H^{(ℓ+1)} = ∑_y (H^{⊗ n})_{x, y} a_y`
([BostanciHaferkampNirkheZhandry2026], Section 6.3). -/
theorem fockHadamard_mul_annihilateOp_mul_fockHadamard (x : BitString n) :
    fockHadamard n ℓ * annihilateOp ℓ x * fockHadamard n (ℓ + 1) =
      ∑ y : BitString n, hadamardN n x y • annihilateOp ℓ y := by
  have h := congrArg Matrix.conjTranspose (fockHadamard_mul_createOp_mul_fockHadamard n ℓ x)
  rw [conjTranspose_mul, conjTranspose_mul, (fockHadamard_isHermitian n ℓ).eq,
    (fockHadamard_isHermitian n (ℓ + 1)).eq, createOp_conjTranspose, conjTranspose_sum] at h
  rw [Matrix.mul_assoc, h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [conjTranspose_smul, createOp_conjTranspose]
  congr 1
  have hsym := congrFun (congrFun (hadamardN_isHermitian n).eq x) y
  simpa only [conjTranspose_apply] using hsym

end MomentumBasis

/-! ### Quasi-even condensate predicates and diagonal projectors -/

section QECProjectors

variable (n ℓ : ℕ)

/-- Number of bosons outside the `0`-momentum mode: `ℓ - fockOcc s 0`. -/
def nonZeroOcc (s : Sym (BitString n) ℓ) : ℕ :=
  ℓ - fockOcc s 0

/-- Definitional formula for `nonZeroOcc`. -/
theorem nonZeroOcc_eq (s : Sym (BitString n) ℓ) :
    nonZeroOcc n ℓ s = ℓ - fockOcc s 0 := by rfl

/-- Number of nonzero momentum modes `x ≠ 0` occupied by an odd number of bosons. -/
@[expose] def oddNonZeroCount (s : Sym (BitString n) ℓ) : ℕ :=
  (univ.filter fun x : BitString n => x ≠ 0 ∧ Odd (fockOcc s x)).card

/-- An `r`-condensate has at most `r` bosons outside the `0`-momentum mode. -/
@[expose] def IsCondensate (r : ℕ) (s : Sym (BitString n) ℓ) : Prop :=
  nonZeroOcc n ℓ s ≤ r

/-- An `o`-quasi-even state has at most `o` odd nonzero momentum modes. -/
@[expose] def IsQuasiEven (o : ℕ) (s : Sym (BitString n) ℓ) : Prop :=
  oddNonZeroCount n ℓ s ≤ o

/-- An `(r, o)`-quasi-even condensate ([BostanciHaferkampNirkheZhandry2026], Definition 8.1). -/
@[expose] def IsQEC (r o : ℕ) (s : Sym (BitString n) ℓ) : Prop :=
  IsCondensate n ℓ r s ∧ IsQuasiEven n ℓ o s

instance (r : ℕ) (s : Sym (BitString n) ℓ) : Decidable (IsCondensate n ℓ r s) :=
  inferInstanceAs (Decidable (nonZeroOcc n ℓ s ≤ r))

instance (o : ℕ) (s : Sym (BitString n) ℓ) : Decidable (IsQuasiEven n ℓ o s) :=
  inferInstanceAs (Decidable (oddNonZeroCount n ℓ s ≤ o))

instance (r o : ℕ) (s : Sym (BitString n) ℓ) : Decidable (IsQEC n ℓ r o s) :=
  inferInstanceAs (Decidable (IsCondensate n ℓ r s ∧ IsQuasiEven n ℓ o s))

theorem sum_nonZero_fockOcc (s : Sym (BitString n) ℓ) :
    ∑ x ∈ univ.erase (0 : BitString n), fockOcc s x = nonZeroOcc n ℓ s := by
  have h := Finset.add_sum_erase univ (fockOcc s) (mem_univ (0 : BitString n))
  rw [sum_fockOcc] at h
  unfold nonZeroOcc
  omega

/-- Every nonzero mode of an `r`-condensate has occupation at most `r`. -/
theorem fockOcc_le_of_isCondensate {n ℓ r : ℕ} {s : Sym (BitString n) ℓ}
    (hs : IsCondensate n ℓ r s) {x : BitString n} (hx : x ≠ 0) :
    fockOcc s x ≤ r :=
  (Finset.single_le_sum (f := fockOcc s) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hx, mem_univ x⟩)).trans ((sum_nonZero_fockOcc n ℓ s).le.trans hs)

/-- If some nonzero mode `z` is occupied in `s`, then `fockOcc s 0 + 1 ≤ ℓ`. -/
theorem fockOcc_zero_add_one_le {n ℓ : ℕ} {s : Sym (BitString n) ℓ}
    {z : BitString n} (hz : z ≠ 0) (hzu : z ∈ s) :
    fockOcc s 0 + 1 ≤ ℓ := by
  have hz1 : 1 ≤ fockOcc s z := fockOcc_pos_iff_mem.mpr hzu
  have hle : fockOcc s z ≤ nonZeroOcc n ℓ s :=
    (Finset.single_le_sum (f := fockOcc s) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hz, mem_univ z⟩)).trans_eq (sum_nonZero_fockOcc n ℓ s)
  have h0 := fockOcc_le s 0
  rw [nonZeroOcc_eq] at hle
  omega

@[simp, scoped grind =]
theorem nonZeroOcc_zeroModeSym : nonZeroOcc n ℓ (zeroModeSym n ℓ) = 0 := by
  simp [nonZeroOcc, zeroModeSym]

@[simp, scoped grind =]
theorem oddNonZeroCount_zeroModeSym : oddNonZeroCount n ℓ (zeroModeSym n ℓ) = 0 := by
  simp only [oddNonZeroCount, zeroModeSym, fockOcc_replicate, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro x _ ⟨hx, hodd⟩
  rw [ite_eq_right hx] at hodd
  exact Nat.not_odd_zero hodd

theorem oddNonZeroCount_le_nonZeroOcc (s : Sym (BitString n) ℓ) :
    oddNonZeroCount n ℓ s ≤ nonZeroOcc n ℓ s := by
  rw [← sum_nonZero_fockOcc n ℓ s, oddNonZeroCount]
  calc (univ.filter fun x : BitString n => x ≠ 0 ∧ Odd (fockOcc s x)).card
      = ∑ _x ∈ univ.filter (fun x : BitString n => x ≠ 0 ∧ Odd (fockOcc s x)), 1 := by simp
    _ ≤ ∑ x ∈ univ.filter (fun x : BitString n => x ≠ 0 ∧ Odd (fockOcc s x)), fockOcc s x := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨k, hk⟩ := (mem_filter.mp hx).2.2
        omega
    _ ≤ ∑ x ∈ univ.erase (0 : BitString n), fockOcc s x := by
        refine Finset.sum_le_sum_of_subset fun x hx => ?_
        exact mem_erase.mpr ⟨(mem_filter.mp hx).2.1, mem_univ x⟩

/-- Diagonal projector `Con_r` onto `r`-condensates in the momentum Fock basis. -/
@[expose] def conProj (r : ℕ) : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  diagonal fun s => if IsCondensate n ℓ r s then 1 else 0

/-- Diagonal projector `QE_o` onto `o`-quasi-even states in the momentum Fock basis. -/
@[expose] def qeProj (o : ℕ) : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  diagonal fun s => if IsQuasiEven n ℓ o s then 1 else 0

/-- Diagonal projector `QE_{=o}` onto states with exactly `o` odd nonzero momentum modes. -/
@[expose] def qeEqProj (o : ℕ) : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  diagonal fun s => if oddNonZeroCount n ℓ s = o then 1 else 0

/-- Diagonal projector `QE_{≥ o}` onto states with at least `o` odd nonzero momentum modes. -/
@[expose] def qeGeProj (o : ℕ) : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  diagonal fun s => if o ≤ oddNonZeroCount n ℓ s then 1 else 0

/-- Diagonal projector `QEC_{(r, o)}` onto `(r, o)`-quasi-even condensates. -/
@[expose] def qecProj (r o : ℕ) : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  diagonal fun s => if IsQEC n ℓ r o s then 1 else 0

theorem conProj_mul_conProj (r₁ r₂ : ℕ) :
    conProj n ℓ r₁ * conProj n ℓ r₂ = conProj n ℓ (min r₁ r₂) := by
  simp only [conProj, diagonal_mul_diagonal, IsCondensate]
  congr 1; funext s
  by_cases h1 : nonZeroOcc n ℓ s ≤ r₁ <;> by_cases h2 : nonZeroOcc n ℓ s ≤ r₂ <;> simp [h1, h2]

theorem qeProj_mul_qeProj (o₁ o₂ : ℕ) :
    qeProj n ℓ o₁ * qeProj n ℓ o₂ = qeProj n ℓ (min o₁ o₂) := by
  simp only [qeProj, diagonal_mul_diagonal, IsQuasiEven]
  congr 1; funext s
  by_cases h1 : oddNonZeroCount n ℓ s ≤ o₁ <;> by_cases h2 : oddNonZeroCount n ℓ s ≤ o₂ <;>
    simp [h1, h2]

theorem one_sub_qeProj (o : ℕ) :
    1 - qeProj n ℓ o = qeGeProj n ℓ (o + 1) := by
  ext t s
  simp only [Matrix.sub_apply, Matrix.one_apply, qeProj, qeGeProj, IsQuasiEven, diagonal_apply]
  by_cases hts : t = s
  · subst hts
    by_cases hle : oddNonZeroCount n ℓ t ≤ o
    · simp [hle, show ¬o + 1 ≤ oddNonZeroCount n ℓ t by omega]
    · simp [hle, show o + 1 ≤ oddNonZeroCount n ℓ t by omega]
  · simp [hts]

theorem qeGeProj_mul_qeProj_eq_zero {o₁ o₂ : ℕ} (h : o₂ < o₁) :
    qeGeProj n ℓ o₁ * qeProj n ℓ o₂ = 0 := by
  ext t s
  simp only [qeGeProj, qeProj, IsQuasiEven, diagonal_mul_diagonal, diagonal_apply,
    Matrix.zero_apply]
  by_cases hts : t = s
  · subst hts
    by_cases hle : o₁ ≤ oddNonZeroCount n ℓ t
    · simp [hle, show ¬oddNonZeroCount n ℓ t ≤ o₂ by omega]
    · simp [hle]
  · simp [hts]

theorem normBound_conProj (r : ℕ) : NormBound (conProj n ℓ r) 1 :=
  normBound_diagonal_ite _

theorem normBound_qeProj (o : ℕ) : NormBound (qeProj n ℓ o) 1 :=
  normBound_diagonal_ite _

theorem normBound_qeGeProj (o : ℕ) : NormBound (qeGeProj n ℓ o) 1 :=
  normBound_diagonal_ite _

/-- Any `0`-momentum basis ket lies in `Con_0`. -/
theorem conProj_zero_toEuclideanLin_zeroModeSym :
    (conProj n ℓ 0).toEuclideanLin (ket (zeroModeSym n ℓ)) = ket (zeroModeSym n ℓ) := by
  ext s
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, conProj, mulVec_diagonal, ket_apply,
    IsCondensate]
  by_cases hs : s = zeroModeSym n ℓ
  · subst hs; simp
  · simp [hs]

end QECProjectors

/-! ### Spectral `cfc` operator-norm helper -/

section SpectralBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral operator-norm bound for the continuous functional calculus `cfc f A` of a Hermitian
matrix `A`: if `|f (hA.eigenvalues i)| ≤ B` for every eigenvalue index `i`, then
`NormBound (cfc f A) B`. -/
theorem normBound_cfc_of_abs_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ i : ι, |f (hA.eigenvalues i)| ≤ B) :
    NormBound (cfc f A) B := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact NormBound.of_isEmpty _ _
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf i₀)
  intro φ
  have hcont : ContinuousOn f (spectrum ℝ A) :=
    Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix A f
  have hU : ((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ)ᴴ *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 :=
    (Matrix.conjTranspose_conjTranspose (hA.eigenvectorUnitary : Matrix ι ι ℂ)).symm ▸
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hsq : ‖(cfc f A).toEuclideanLin φ‖ ^ 2 ≤ (B * ‖φ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    have hmul : (cfc f A)ᴴ * cfc f A = cfc (fun x : ℝ => (f x) ^ 2) A := by
      rw [show (cfc f A)ᴴ = cfc f A from by
          simpa only [Matrix.star_eq_conjTranspose] using
            (cfc_predicate f A : IsSelfAdjoint (cfc f A)).star_eq,
        ← cfc_mul f f A hcont hcont]
      exact cfc_congr fun x _ => (sq (f x)).symm
    have h2 := Matrix.sum_norm_sq_mulVec_eq_re_dotProduct (cfc f A) φ.ofLp
    rw [hmul, hA.re_star_dotProduct_cfc_mulVec] at h2
    have hparseval : ∑ i : ι, ‖((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ φ.ofLp) i‖ ^ 2 =
        ∑ i : ι, ‖φ.ofLp i‖ ^ 2 := by
      rw [Matrix.sum_norm_sq_isometry_mulVec hU φ.ofLp, Matrix.re_star_dotProduct_self]
    rw [← hparseval, Finset.mul_sum]
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, RCLike.re_to_complex] using
      h2.le.trans (Finset.sum_le_sum fun i _ => by
        have hfi : f (hA.eigenvalues i) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
        gcongr)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _)) two_ne_zero).mp hsq

end SpectralBound

end Cslib.Quantum.CompressedOracle.SecondQuantization
