/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Substitution
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Nat.Card
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Trivalent table synthesis and finite-extension field descent

Every Boolean-indexed table over a commutative semiring has an exact trivalent realization whose
volume grows at most linearly in the number of table entries. The construction builds an
enabled-bit binary splitting tree using three-port copy and conjunction vertices, then pins the
root enable wire to `true`.

Given a trivalent open bit network over a finite field extension `E / K` of degree `d`, choosing
a `K`-basis of `E` and a `K`-linear functional `π : E →ₗ[K] K` with `π 1 = 1` expands the
contraction product along a linear chain of basis indices carried on `⌈log₂ d⌉` Boolean wires per
step. Synthesizing each augmented local table over `K` produces a trivalent network over `K`
computing `π ∘ N.contraction` with volume at most `448 * d ^ 2 * Nat.card V`, in any
characteristic (including when the characteristic divides `d`).

This adapts the dense table synthesis (`OAI.LinearAlgebra.MatrixExponent.Network.Dense`) and
arbitrary-characteristic field descent (`OAI.LinearAlgebra.MatrixExponent.Descent`) of
[OpenAI2026MatrixExponentNineFourths] (Lemma 27.1) natively onto `OpenBitNetwork`.

## Main results

* `OpenBitNetwork.exists_trivalent_table`: every table `(I → Bool) → R` over a commutative
  semiring has an exact trivalent network of volume at most `14 * 2 ^ Nat.card I`.
* `OpenBitNetwork.exists_field_descent`: descends any trivalent network over a finite extension
  `E / K` along any `K`-linear functional `π : E →ₗ[K] K` with `π 1 = 1`, with volume at most
  `448 * (Module.finrank K E) ^ 2 * Nat.card V`.
* `OpenBitNetwork.exists_field_descent_of_algebraMap`: descends any trivalent network over `E`
  whose contraction lands in `algebraMap K E` back to a trivalent network over `K`.
-/

namespace Cslib.Circuits.Frontier.OpenBitNetwork

section TableSynthesis

/-- A single-vertex, edge-free network on three exterior bits. -/
private def ternaryVertex (R : Type*) (t : Bool → Bool → Bool → R) :
    OpenBitNetwork R (Fin 3) Unit Empty where
  src := Empty.elim
  tgt := Empty.elim
  site _ := ()
  tensor _ _ z := t (z 0) (z 1) (z 2)
  tensor_congr _ _ _ _ := rfl
  exterior_congr _ _ _ _ h := by rw [h 0 rfl, h 1 rfl, h 2 rfl]

private theorem trivalent_ternaryVertex {R : Type*} (t : Bool → Bool → Bool → R) :
    (ternaryVertex R t).Trivalent := by
  rintro ⟨⟩
  change Nat.card {e : Empty // _} + Nat.card {e : Empty // _} +
    Nat.card {i : Fin 3 // () = ()} ≤ 3
  simp [Nat.card_eq_fintype_card]

private theorem volume_ternaryVertex {R : Type*} (t : Bool → Bool → Bool → R) :
    (ternaryVertex R t).volume = 4 := by
  simp [volume, Nat.card_eq_fintype_card]

private theorem contraction_ternaryVertex {R : Type*} [CommSemiring R]
    (t : Bool → Bool → Bool → R) (z : Fin 3 → Bool) :
    (ternaryVertex R t).contraction z = t (z 0) (z 1) (z 2) := by
  classical
  simp [TensorNetwork.contraction, ternaryVertex]

/-- Copy vertex enforcing `z 1 = z 0` and `z 2 = z 0`. -/
private def copyVertex (R : Type*) [CommSemiring R] : OpenBitNetwork R (Fin 3) Unit Empty :=
  ternaryVertex R fun a b c => if b = a ∧ c = a then 1 else 0

/-- Masked-negated conjunction vertex enforcing `z 2 = (z 0 && !z 1)`. -/
private def andNotVertex (R : Type*) [CommSemiring R] : OpenBitNetwork R (Fin 3) Unit Empty :=
  ternaryVertex R fun a b c => if c = (a && !b) then 1 else 0

/-- Conjunction vertex enforcing `z 2 = (z 0 && z 1)`. -/
private def andVertex (R : Type*) [CommSemiring R] : OpenBitNetwork R (Fin 3) Unit Empty :=
  ternaryVertex R fun a b c => if c = (a && b) then 1 else 0

/-- Fixed component tags in one binary-splitting step. -/
private inductive StepTag
  | lo | hi | splitEn | splitHead | gateLo | gateHi
  deriving DecidableEq

private def stepTagEquivFin : StepTag ≃ Fin 6 where
  toFun
    | .lo => 0 | .hi => 1 | .splitEn => 2 | .splitHead => 3 | .gateLo => 4 | .gateHi => 5
  invFun
    | 0 => .lo | 1 => .hi | 2 => .splitEn | 3 => .splitHead | 4 => .gateLo | 5 => .gateHi
  left_inv x := by cases x <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega

private instance : Fintype StepTag := Fintype.ofEquiv (Fin 6) stepTagEquivFin.symm

/-- Fixed internal wire tags in one binary-splitting step. -/
private inductive StepWireTag
  | enA | enB | b0A | b0B | en0 | en1
  deriving DecidableEq

private def stepWireTagEquivFin : StepWireTag ≃ Fin 6 where
  toFun
    | .enA => 0 | .enB => 1 | .b0A => 2 | .b0B => 3 | .en0 => 4 | .en1 => 5
  invFun
    | 0 => .enA | 1 => .enB | 2 => .b0A | 3 => .b0B | 4 => .en0 | 5 => .en1
  left_inv x := by cases x <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega

private instance : Fintype StepWireTag := Fintype.ofEquiv (Fin 6) stepWireTagEquivFin.symm

private abbrev StepComp (r : ℕ) := StepTag ⊕ Fin r

private abbrev StepWire (r : ℕ) := StepWireTag ⊕ (Fin r ⊕ Fin r)

private def StepLeg (r : ℕ) : StepComp r → Type
  | .inl .lo => Unit ⊕ Fin r
  | .inl .hi => Unit ⊕ Fin r
  | .inl _ => Fin 3
  | .inr _ => Fin 3

private instance (r : ℕ) (c : StepComp r) : Finite (StepLeg r c) := by
  rcases c with t | j
  · cases t <;> dsimp [StepLeg] <;> infer_instance
  · dsimp [StepLeg]; infer_instance

private def stepLegFwd (r : ℕ) :
    (StepWire r ⊕ StepWire r) ⊕ (Unit ⊕ Fin (r + 1)) → Σ c : StepComp r, StepLeg r c
  | .inl (.inl (.inl .enA)) => ⟨.inl .splitEn, (1 : Fin 3)⟩
  | .inl (.inl (.inl .enB)) => ⟨.inl .splitEn, (2 : Fin 3)⟩
  | .inl (.inl (.inl .b0A)) => ⟨.inl .splitHead, (1 : Fin 3)⟩
  | .inl (.inl (.inl .b0B)) => ⟨.inl .splitHead, (2 : Fin 3)⟩
  | .inl (.inl (.inl .en0)) => ⟨.inl .gateLo, (2 : Fin 3)⟩
  | .inl (.inl (.inl .en1)) => ⟨.inl .gateHi, (2 : Fin 3)⟩
  | .inl (.inl (.inr (.inl j))) => ⟨.inr j, (1 : Fin 3)⟩
  | .inl (.inl (.inr (.inr j))) => ⟨.inr j, (2 : Fin 3)⟩
  | .inl (.inr (.inl .enA)) => ⟨.inl .gateLo, (0 : Fin 3)⟩
  | .inl (.inr (.inl .enB)) => ⟨.inl .gateHi, (0 : Fin 3)⟩
  | .inl (.inr (.inl .b0A)) => ⟨.inl .gateLo, (1 : Fin 3)⟩
  | .inl (.inr (.inl .b0B)) => ⟨.inl .gateHi, (1 : Fin 3)⟩
  | .inl (.inr (.inl .en0)) => ⟨.inl .lo, Sum.inl ()⟩
  | .inl (.inr (.inl .en1)) => ⟨.inl .hi, Sum.inl ()⟩
  | .inl (.inr (.inr (.inl j))) => ⟨.inl .lo, Sum.inr j⟩
  | .inl (.inr (.inr (.inr j))) => ⟨.inl .hi, Sum.inr j⟩
  | .inr (.inl ()) => ⟨.inl .splitEn, (0 : Fin 3)⟩
  | .inr (.inr i) => Fin.cases ⟨.inl .splitHead, (0 : Fin 3)⟩ (fun j => ⟨.inr j, (0 : Fin 3)⟩) i

private def stepLegInv (r : ℕ) :
    (Σ c : StepComp r, StepLeg r c) → (StepWire r ⊕ StepWire r) ⊕ (Unit ⊕ Fin (r + 1))
  | ⟨.inl .lo, Sum.inl ()⟩ => .inl (.inr (.inl .en0))
  | ⟨.inl .lo, Sum.inr j⟩ => .inl (.inr (.inr (.inl j)))
  | ⟨.inl .hi, Sum.inl ()⟩ => .inl (.inr (.inl .en1))
  | ⟨.inl .hi, Sum.inr j⟩ => .inl (.inr (.inr (.inr j)))
  | ⟨.inl .splitEn, (0 : Fin 3)⟩ => .inr (.inl ())
  | ⟨.inl .splitEn, (1 : Fin 3)⟩ => .inl (.inl (.inl .enA))
  | ⟨.inl .splitEn, (2 : Fin 3)⟩ => .inl (.inl (.inl .enB))
  | ⟨.inl .splitHead, (0 : Fin 3)⟩ => .inr (.inr 0)
  | ⟨.inl .splitHead, (1 : Fin 3)⟩ => .inl (.inl (.inl .b0A))
  | ⟨.inl .splitHead, (2 : Fin 3)⟩ => .inl (.inl (.inl .b0B))
  | ⟨.inl .gateLo, (0 : Fin 3)⟩ => .inl (.inr (.inl .enA))
  | ⟨.inl .gateLo, (1 : Fin 3)⟩ => .inl (.inr (.inl .b0A))
  | ⟨.inl .gateLo, (2 : Fin 3)⟩ => .inl (.inl (.inl .en0))
  | ⟨.inl .gateHi, (0 : Fin 3)⟩ => .inl (.inr (.inl .enB))
  | ⟨.inl .gateHi, (1 : Fin 3)⟩ => .inl (.inr (.inl .b0B))
  | ⟨.inl .gateHi, (2 : Fin 3)⟩ => .inl (.inl (.inl .en1))
  | ⟨.inr j, (0 : Fin 3)⟩ => .inr (.inr j.succ)
  | ⟨.inr j, (1 : Fin 3)⟩ => .inl (.inl (.inr (.inl j)))
  | ⟨.inr j, (2 : Fin 3)⟩ => .inl (.inl (.inr (.inr j)))

private def stepLegsEquiv (r : ℕ) :
    (StepWire r ⊕ StepWire r) ⊕ (Unit ⊕ Fin (r + 1)) ≃ Σ c : StepComp r, StepLeg r c where
  toFun := stepLegFwd r
  invFun := stepLegInv r
  left_inv x := by
    rcases x with ((t | (j | j)) | (t | (j | j))) | (⟨⟩ | i)
    · cases t <;> rfl
    · rfl
    · rfl
    · cases t <;> rfl
    · rfl
    · rfl
    · rfl
    · exact Fin.cases rfl (fun _ => rfl) i
  right_inv y := by
    rcases y with ⟨t | j, l⟩
    · cases t
      · rcases l with ⟨⟩ | j <;> rfl
      · rcases l with ⟨⟩ | j <;> rfl
      · rcases l with ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | omega
      · rcases l with ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | omega
      · rcases l with ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | omega
      · rcases l with ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | omega
    · rcases l with ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | omega

/-- Unique wire assignment satisfying every copy and conjunction gate in the splitting step. -/
private def forcedWire {r : ℕ} (x : Unit ⊕ Fin (r + 1) → Bool) : StepWire r → Bool
  | .inl .enA => x (.inl ())
  | .inl .enB => x (.inl ())
  | .inl .b0A => x (.inr 0)
  | .inl .b0B => x (.inr 0)
  | .inl .en0 => x (.inl ()) && !x (.inr 0)
  | .inl .en1 => x (.inl ()) && x (.inr 0)
  | .inr (.inl j) => x (.inr j.succ)
  | .inr (.inr j) => x (.inr j.succ)

private theorem prod_stepTag {M : Type*} [CommMonoid M] (g : StepTag → M) :
    ∏ t : StepTag, g t = g .lo * g .hi * g .splitEn * g .splitHead * g .gateLo * g .gateHi := by
  rw [← stepTagEquivFin.symm.prod_comp, Fin.prod_univ_six]
  rfl

private theorem sum_stepTag (g : StepTag → ℕ) :
    ∑ t : StepTag, g t = g .lo + g .hi + g .splitEn + g .splitHead + g .gateLo + g .gateHi := by
  rw [← stepTagEquivFin.symm.sum_comp, Fin.sum_univ_six]
  rfl

/-- Any internal wire assignment differing from `forcedWire x` violates one of the gate factors. -/
private theorem step_gates_zero_of_ne {R : Type*} [CommSemiring R] {r : ℕ}
    (x : Unit ⊕ Fin (r + 1) → Bool) {γ : StepWire r → Bool} (hne : γ ≠ forcedWire x) :
    (if γ (.inl .enA) = x (.inl ()) ∧ γ (.inl .enB) = x (.inl ()) then (1 : R) else 0) *
      (if γ (.inl .b0A) = x (.inr 0) ∧ γ (.inl .b0B) = x (.inr 0) then 1 else 0) *
      (if γ (.inl .en0) = (γ (.inl .enA) && !γ (.inl .b0A)) then 1 else 0) *
      (if γ (.inl .en1) = (γ (.inl .enB) && γ (.inl .b0B)) then 1 else 0) *
      (∏ j : Fin r,
        if γ (.inr (.inl j)) = x (.inr j.succ) ∧ γ (.inr (.inr j)) = x (.inr j.succ)
        then 1 else 0) = 0 := by
  by_contra hnz
  have hEn : γ (.inl .enA) = x (.inl ()) ∧ γ (.inl .enB) = x (.inl ()) :=
    by_contra fun h => hnz (by simp [h])
  have hB0 : γ (.inl .b0A) = x (.inr 0) ∧ γ (.inl .b0B) = x (.inr 0) :=
    by_contra fun h => hnz (by simp [h])
  have h0 : γ (.inl .en0) = (γ (.inl .enA) && !γ (.inl .b0A)) :=
    by_contra fun h => hnz (by simp [h])
  have h1 : γ (.inl .en1) = (γ (.inl .enB) && γ (.inl .b0B)) :=
    by_contra fun h => hnz (by simp [h])
  have hall (j : Fin r) :
      γ (.inr (.inl j)) = x (.inr j.succ) ∧ γ (.inr (.inr j)) = x (.inr j.succ) :=
    by_contra fun h => hnz (by rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right h),
      mul_zero])
  refine hne (funext fun w => ?_)
  rcases w with t | (j | j)
  · cases t <;> first | exact hEn.1 | exact hEn.2 | exact hB0.1 | exact hB0.2 |
      simpa [forcedWire, hEn.1, hB0.1] using h0 | simpa [forcedWire, hEn.2, hB0.2] using h1
  · exact (hall j).1
  · exact (hall j).2

/-- Vertex type of each component in the binary-splitting step. -/
private def stepV (V₀ V₁ : Type) (r : ℕ) : StepComp r → Type
  | .inl .lo => V₀
  | .inl .hi => V₁
  | _ => Unit

/-- Internal edge type of each component in the binary-splitting step. -/
private def stepE (E₀ E₁ : Type) (r : ℕ) : StepComp r → Type
  | .inl .lo => E₀
  | .inl .hi => E₁
  | _ => Empty

private instance {V₀ V₁ : Type} [Fintype V₀] [Fintype V₁] {r : ℕ} (c : StepComp r) :
    Fintype (stepV V₀ V₁ r c) := by
  rcases c with t | j
  · cases t <;> dsimp [stepV] <;> infer_instance
  · dsimp [stepV]; infer_instance

private instance {E₀ E₁ : Type} [Fintype E₀] [Fintype E₁] {r : ℕ} (c : StepComp r) :
    Fintype (stepE E₀ E₁ r c) := by
  rcases c with t | j
  · cases t <;> dsimp [stepE] <;> infer_instance
  · dsimp [stepE]; infer_instance

private instance {E₀ E₁ : Type} [DecidableEq E₀] [DecidableEq E₁] {r : ℕ} (c : StepComp r) :
    DecidableEq (stepE E₀ E₁ r c) := by
  rcases c with t | j
  · cases t <;> dsimp [stepE] <;> infer_instance
  · dsimp [stepE]; infer_instance

/-- Family of components assembled in one binary-splitting step. -/
private def stepB {R : Type*} [CommSemiring R] {r : ℕ} {V₀ E₀ V₁ E₁ : Type}
    [Fintype V₀] [Fintype E₀] [Fintype V₁] [Fintype E₁]
    (N₀ : OpenBitNetwork R (Unit ⊕ Fin r) V₀ E₀)
    (N₁ : OpenBitNetwork R (Unit ⊕ Fin r) V₁ E₁) :
    ∀ c : StepComp r, OpenBitNetwork R (StepLeg r c) (stepV V₀ V₁ r c) (stepE E₀ E₁ r c)
  | .inl .lo => N₀
  | .inl .hi => N₁
  | .inl .splitEn => copyVertex R
  | .inl .splitHead => copyVertex R
  | .inl .gateLo => andNotVertex R
  | .inl .gateHi => andVertex R
  | .inr _ => copyVertex R

/-- Binary-splitting network combining `N₀` and `N₁`. -/
private def stepNet {R : Type*} [CommSemiring R] {r : ℕ} {V₀ E₀ V₁ E₁ : Type}
    [Fintype V₀] [Fintype E₀] [Fintype V₁] [Fintype E₁]
    (N₀ : OpenBitNetwork R (Unit ⊕ Fin r) V₀ E₀)
    (N₁ : OpenBitNetwork R (Unit ⊕ Fin r) V₁ E₁) :
    OpenBitNetwork R (Unit ⊕ Fin (r + 1)) (Σ c : StepComp r, stepV V₀ V₁ r c)
      ((Σ c : StepComp r, stepE E₀ E₁ r c) ⊕ StepWire r) :=
  (disjointUnion (stepB N₀ N₁)).connect (stepLegsEquiv r)

private theorem trivalent_stepNet {R : Type*} [CommSemiring R] {r : ℕ} {V₀ E₀ V₁ E₁ : Type}
    [Fintype V₀] [Fintype E₀] [Fintype V₁] [Fintype E₁]
    (N₀ : OpenBitNetwork R (Unit ⊕ Fin r) V₀ E₀) (hN₀ : N₀.Trivalent)
    (N₁ : OpenBitNetwork R (Unit ⊕ Fin r) V₁ E₁) (hN₁ : N₁.Trivalent) :
    (stepNet N₀ N₁).Trivalent := by
  refine Trivalent.connect _ _ (trivalent_disjointUnion (stepB N₀ N₁) fun c => ?_)
  rcases c with t | j
  · cases t <;> first | exact hN₀ | exact hN₁ | exact trivalent_ternaryVertex _
  · exact trivalent_ternaryVertex _

private theorem volume_stepNet {R : Type*} [CommSemiring R] {r : ℕ} {V₀ E₀ V₁ E₁ : Type}
    [Fintype V₀] [Fintype E₀] [Fintype V₁] [Fintype E₁]
    (N₀ : OpenBitNetwork R (Unit ⊕ Fin r) V₀ E₀)
    (N₁ : OpenBitNetwork R (Unit ⊕ Fin r) V₁ E₁) :
    (stepNet N₀ N₁).volume = N₀.volume + N₁.volume + 2 * r + 10 := by
  have hvc := (disjointUnion (stepB N₀ N₁)).volume_connect (stepLegsEquiv r)
  rw [volume_disjointUnion, Fintype.sum_sum_type, sum_stepTag] at hvc
  have hcard : Nat.card (StepWire r) = 6 + 2 * r := by
    simp only [StepWire, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_congr stepWireTagEquivFin]
    omega
  have hv (t : Bool → Bool → Bool → R) : (ternaryVertex R t).volume = 4 := volume_ternaryVertex _
  rw [hcard] at hvc
  change (stepNet N₀ N₁).volume + (6 + 2 * r) = N₀.volume + N₁.volume + (copyVertex R).volume +
    (copyVertex R).volume + (andNotVertex R).volume + (andVertex R).volume +
    ∑ _ : Fin r, (copyVertex R).volume at hvc
  simp only [copyVertex, andNotVertex, andVertex, hv, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hvc
  omega

private theorem contraction_stepNet {R : Type*} [CommSemiring R] {r : ℕ} {V₀ E₀ V₁ E₁ : Type}
    [Fintype V₀] [Fintype E₀] [DecidableEq E₀] [Fintype V₁] [Fintype E₁] [DecidableEq E₁]
    (f : (Fin (r + 1) → Bool) → R)
    (N₀ : OpenBitNetwork R (Unit ⊕ Fin r) V₀ E₀)
    (hc₀ : ∀ x, N₀.contraction x = if x (.inl ()) then f (Fin.cons false (x ∘ Sum.inr)) else 1)
    (N₁ : OpenBitNetwork R (Unit ⊕ Fin r) V₁ E₁)
    (hc₁ : ∀ x, N₁.contraction x = if x (.inl ()) then f (Fin.cons true (x ∘ Sum.inr)) else 1)
    (x : Unit ⊕ Fin (r + 1) → Bool) :
    (stepNet N₀ N₁).contraction x = if x (.inl ()) then f (x ∘ Sum.inr) else 1 := by
  classical
  rw [stepNet, contraction_connect]
  have hterm (γ : StepWire r → Bool) :
      (disjointUnion (stepB N₀ N₁)).contraction
        (Sum.elim (Sum.elim γ γ) x ∘ (stepLegsEquiv r).symm) =
        N₀.contraction
            (fun i => (Sum.elim (Sum.elim γ γ) x ∘ (stepLegsEquiv r).symm) ⟨.inl .lo, i⟩) *
        N₁.contraction
            (fun i => (Sum.elim (Sum.elim γ γ) x ∘ (stepLegsEquiv r).symm) ⟨.inl .hi, i⟩) *
        ((if γ (.inl .enA) = x (.inl ()) ∧ γ (.inl .enB) = x (.inl ()) then 1 else 0) *
         (if γ (.inl .b0A) = x (.inr 0) ∧ γ (.inl .b0B) = x (.inr 0) then 1 else 0) *
         (if γ (.inl .en0) = (γ (.inl .enA) && !γ (.inl .b0A)) then 1 else 0) *
         (if γ (.inl .en1) = (γ (.inl .enB) && γ (.inl .b0B)) then 1 else 0) *
         ∏ j : Fin r,
           if γ (.inr (.inl j)) = x (.inr j.succ) ∧ γ (.inr (.inr j)) = x (.inr j.succ)
           then 1 else 0) := by
    rw [contraction_disjointUnion, Fintype.prod_sum_type, prod_stepTag]
    simp only [mul_assoc]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl ?_)
    refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_
      (Finset.prod_congr rfl fun j _ => ?_)))) <;>
      exact (contraction_ternaryVertex _ _).trans (by
        simp only [stepLegsEquiv, stepLegInv, Equiv.coe_fn_symm_mk, Function.comp_apply,
          Sum.elim_inl, Sum.elim_inr]
        split_ifs with h <;> simp [h])
  simp_rw [hterm]
  rw [Finset.sum_eq_single (forcedWire x)]
  · have hcons : Fin.cons (x (.inr 0)) (x ∘ Sum.inr ∘ Fin.succ) = x ∘ Sum.inr :=
      funext (Fin.cases rfl fun _ => rfl)
    have hlo : (fun i : Unit ⊕ Fin r => (Sum.elim (Sum.elim (forcedWire x) (forcedWire x)) x ∘
        (stepLegsEquiv r).symm) ⟨.inl .lo, i⟩) ∘ Sum.inr = x ∘ Sum.inr ∘ Fin.succ := rfl
    have hhi : (fun i : Unit ⊕ Fin r => (Sum.elim (Sum.elim (forcedWire x) (forcedWire x)) x ∘
        (stepLegsEquiv r).symm) ⟨.inl .hi, i⟩) ∘ Sum.inr = x ∘ Sum.inr ∘ Fin.succ := rfl
    rw [hc₀, hc₁, hlo, hhi]
    simp only [stepLegsEquiv, stepLegInv, Equiv.coe_fn_symm_mk, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr, forcedWire, and_self, ite_true, Finset.prod_const_one, mul_one]
    by_cases hen : x (.inl ()) = true <;> by_cases hb : x (.inr 0) = true <;>
      simp [hen, hb, ← hcons]
  · intro γ _ hne
    rw [step_gates_zero_of_ne x hne, mul_zero]
  · simp

/-- Controlled (enabled-bit) trivalent table synthesis on `Fin r`: when the enable wire is `true`
the network contracts to `f`, and when `false` it contracts to `1`, with volume satisfying
`N.volume + 2 * r + 12 ≤ 14 * 2 ^ r`. -/
private theorem exists_trivalent_enabled {R : Type*} [CommSemiring R] (r : ℕ)
    (f : (Fin r → Bool) → R) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Unit ⊕ Fin r) V E), N.Trivalent ∧
      N.volume + 2 * r + 12 ≤ 14 * 2 ^ r ∧
      ∀ x, N.contraction x = if x (.inl ()) then f (x ∘ Sum.inr) else 1 := by
  induction r with
  | zero =>
    let N : OpenBitNetwork R (Unit ⊕ Fin 0) Unit Empty :=
      { src := Empty.elim, tgt := Empty.elim, site _ := (),
        tensor _ _ x := if x (.inl ()) then f Fin.elim0 else 1,
        tensor_congr _ _ _ _ := rfl, exterior_congr _ _ _ _ h := by rw [h (.inl ()) rfl] }
    refine ⟨Unit, Empty, inferInstance, inferInstance, inferInstance, N, ?_, ?_, fun x => ?_⟩
    · rintro ⟨⟩
      change Nat.card {e : Empty // _} + Nat.card {e : Empty // _} +
        Nat.card {i : Unit ⊕ Fin 0 // () = ()} ≤ 3
      simp [Nat.card_eq_fintype_card]
    · simp [volume, Nat.card_eq_fintype_card]
    · classical
      simp only [TensorNetwork.contraction, Finset.sum_apply, Fintype.sum_unique,
        Fintype.prod_unique, N]
      congr 2
      exact Subsingleton.elim _ _
  | succ r ih =>
    obtain ⟨V₀, E₀, _, _, _, N₀, hN₀, hv₀, hc₀⟩ := ih fun y => f (Fin.cons false y)
    obtain ⟨V₁, E₁, _, _, _, N₁, hN₁, hv₁, hc₁⟩ := ih fun y => f (Fin.cons true y)
    refine ⟨_, _, inferInstance, inferInstance, inferInstance, stepNet N₀ N₁,
      trivalent_stepNet N₀ hN₀ N₁ hN₁, ?_, contraction_stepNet f N₀ hc₀ N₁ hc₁⟩
    rw [volume_stepNet, pow_succ]
    omega

/-- Every Boolean-indexed table on any finite port set `I` over a commutative semiring has an exact
trivalent realization of volume at most `14 * 2 ^ Nat.card I`. -/
public theorem exists_trivalent_table {R I : Type*} [CommSemiring R] [Finite I]
    (f : (I → Bool) → R) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R I V E), N.Trivalent ∧ N.volume ≤ 14 * 2 ^ Nat.card I ∧
      ∀ x, N.contraction x = f x := by
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  obtain ⟨V, E, _, _, _, A, hA, hAv, hAc⟩ :=
    exists_trivalent_enabled (R := R) (Nat.card I) (fun y => f (y ∘ e))
  let emb : Fin (Nat.card I) ↪ Unit ⊕ Fin (Nat.card I) := ⟨Sum.inr, Sum.inr_injective⟩
  obtain ⟨P, _, _, hP, hPv, hPc⟩ := A.exists_pin hA emb (fun _ => true)
  obtain ⟨N, hN, hNv, hNc⟩ := P.exists_reindex hP e
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N, hN, by omega, fun x => ?_⟩
  rw [hNc, hPc, hAc, Function.extend_apply' _ _ _ (by simp [emb]), ite_eq_left rfl]
  have h1 : Function.extend emb (x ∘ e.symm) (fun _ => true) ∘ Sum.inr = x ∘ e.symm :=
    funext fun i => emb.injective.extend_apply _ _ i
  rw [h1]
  exact congrArg f (funext fun i => by simp)

end TableSynthesis

section FieldDescent

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- One local factor in the linear basis-index chain for `k + 1` vertices. -/
private noncomputable def chainEntry {d : ℕ} (B : Module.Basis (Fin d) K E) (π : E →ₗ[K] K)
    {k : ℕ} (s : E) (a : Fin (k + 1) → E) (c : Fin k → Fin d) (i : Fin (k + 1)) : K :=
  let v : E := if h : 0 < i.val then B (c ⟨i.val - 1, by omega⟩) * a i else s * a i
  if h' : i.val < k then B.repr v (c ⟨i.val, h'⟩) else π v

/-- Expanding `π (s * ∏ i, a i)` along a length-`k` chain of basis indices. -/
private theorem linearMap_mul_prod_eq_sum_chain {d : ℕ} (B : Module.Basis (Fin d) K E)
    (π : E →ₗ[K] K) :
    ∀ (k : ℕ) (s : E) (a : Fin (k + 1) → E),
      π (s * ∏ i : Fin (k + 1), a i) =
        ∑ c : Fin k → Fin d, ∏ i : Fin (k + 1), chainEntry B π s a c i
  | 0, s, a => by
    simp [chainEntry]
  | k + 1, s, a => by
    rw [Fin.prod_univ_succ, ← mul_assoc]
    conv_lhs => rw [← B.sum_repr (s * a 0)]
    rw [Finset.sum_mul, map_sum]
    simp_rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul,
      linearMap_mul_prod_eq_sum_chain B π k]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin d)).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    symm
    rw [Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    cases i using Fin.cases with
    | zero =>
      by_cases hk : 0 < k
      · simp [chainEntry, hk, Fin.consEquiv]; rfl
      · simp [chainEntry, hk, Fin.consEquiv]
    | succ j =>
      by_cases hk : j.val + 1 < k <;> simp [chainEntry, hk, Fin.consEquiv] <;> rfl

/-- Decode `ℓ` bits to an optional basis index in `Fin d`. -/
private def decodeBasis (d ℓ : ℕ) (b : Fin ℓ → Bool) : Option (Fin d) :=
  if h : (BitString.equivFin ℓ b).val < d then some ⟨_, h⟩ else none

/-- Encode a basis index `j : Fin d` as `ℓ` bits when `d ≤ 2 ^ ℓ`. -/
private def encodeBasis {d ℓ : ℕ} (hd : d ≤ 2 ^ ℓ) (j : Fin d) : Fin ℓ → Bool :=
  (BitString.equivFin ℓ).symm ⟨j.val, j.isLt.trans_le hd⟩

private theorem decodeBasis_encodeBasis {d ℓ : ℕ} (hd : d ≤ 2 ^ ℓ) (j : Fin d) :
    decodeBasis d ℓ (encodeBasis hd j) = some j := by
  simp [decodeBasis, encodeBasis]

private theorem encodeBasis_injective {d ℓ : ℕ} (hd : d ≤ 2 ^ ℓ) :
    Function.Injective (encodeBasis hd) := by
  intro i j h
  have h' := congrArg (BitString.equivFin ℓ) h
  simp only [encodeBasis, Equiv.apply_symm_apply, Fin.ext_iff] at h'
  exact Fin.ext h'

private theorem encodeBasis_decodeBasis {d ℓ : ℕ} (hd : d ≤ 2 ^ ℓ) {b : Fin ℓ → Bool}
    {j : Fin d} (hb : decodeBasis d ℓ b = some j) : encodeBasis hd j = b := by
  simp only [decodeBasis] at hb
  split_ifs at hb with hlt
  have hj : j = ⟨(BitString.equivFin ℓ b).val, hlt⟩ := (Option.some.inj hb).symm
  subst hj
  simp [encodeBasis]

/-- Local `K`-valued factor at vertex `i` of the intermediate chain network. -/
private noncomputable def chainVertexTensor {d ℓ : ℕ} (B : Module.Basis (Fin d) K E)
    (π : E →ₗ[K] K) {k : ℕ} (i : Fin (k + 1)) (a : E) (β : Fin k → Fin ℓ → Bool) : K :=
  let cur : Option E :=
    if h : 0 < i.val then (decodeBasis d ℓ (β ⟨i.val - 1, by omega⟩)).map (fun j => B j * a)
    else some a
  if h' : i.val < k then
    match cur, decodeBasis d ℓ (β ⟨i.val, h'⟩) with
    | some v, some j' => B.repr v j'
    | _, _ => 0
  else
    match cur with
    | some v => π v
    | none => 0

/-- Intermediate `K`-valued open network carrying `ℓ`-bit basis-index bundles along a vertex
chain. -/
private noncomputable def chainNetwork {I V E_edge : Type*} [Finite I] [Finite V] [Finite E_edge]
    {k mE d : ℕ} (ℓ : ℕ) (N : OpenBitNetwork E I V E_edge) (eV : V ≃ Fin (k + 1))
    (eE : E_edge ≃ Fin mE) (B : Module.Basis (Fin d) K E) (π : E →ₗ[K] K) :
    OpenBitNetwork K I (Fin (k + 1)) (Fin mE ⊕ (Fin k × Fin ℓ)) where
  src := Sum.elim (fun e => eV (N.src (eE.symm e))) (fun p => p.1.castSucc)
  tgt := Sum.elim (fun e => eV (N.tgt (eE.symm e))) (fun p => p.1.succ)
  site i := eV (N.site i)
  tensor i α x :=
    chainVertexTensor B π i (N.tensor (eV.symm i) (fun e => α (.inl (eE e))) x)
      (fun j b => α (.inr (j, b)))
  tensor_congr i α α' h := by
    funext x
    have ha : N.tensor (eV.symm i) (fun e => α (.inl (eE e))) x =
        N.tensor (eV.symm i) (fun e => α' (.inl (eE e))) x :=
      congrFun (N.tensor_congr (eV.symm i) _ _ fun e he => h (.inl (eE e)) <|
        he.imp (fun hs => by simp [hs]) (fun ht => by simp [ht])) x
    dsimp only [chainVertexTensor]
    rw [ha]
    have hprev (hi : 0 < i.val) :
        (fun b => α (.inr (⟨i.val - 1, by omega⟩, b))) =
          (fun b => α' (.inr (⟨i.val - 1, by omega⟩, b))) := by
      funext b
      exact h (.inr (⟨i.val - 1, by omega⟩, b)) (Or.inr (Fin.ext (by dsimp; omega)))
    have hnext (hi : i.val < k) :
        (fun b => α (.inr (⟨i.val, hi⟩, b))) =
          (fun b => α' (.inr (⟨i.val, hi⟩, b))) := by
      funext b
      exact h (.inr (⟨i.val, hi⟩, b)) (Or.inl (Fin.ext rfl))
    by_cases hpos : 0 < i.val <;> by_cases hlt : i.val < k
    · simp only [hpos, hlt, ↓reduceDIte, hprev hpos, hnext hlt]
    · simp only [hpos, hlt, ↓reduceDIte, hprev hpos]
    · simp only [hpos, hlt, ↓reduceDIte, hnext hlt]
    · simp only [hpos, hlt, ↓reduceDIte]
  exterior_congr i α x y h := by
    dsimp only [chainVertexTensor]
    rw [N.exterior_congr (eV.symm i) _ x y fun a ha => h a (by simp [ha])]

private theorem card_chain_fiber_le {V E_edge : Type*} {k mE : ℕ} (ℓ : ℕ)
    (eV : V ≃ Fin (k + 1)) (eE : E_edge ≃ Fin mE)
    (endpt : E_edge → V) (step : Fin k → Fin (k + 1)) (hstep : Function.Injective step)
    (i : Fin (k + 1)) :
    Nat.card {e : Fin mE ⊕ (Fin k × Fin ℓ) //
      Sum.elim (fun e => eV (endpt (eE.symm e))) (fun p => step p.1) e = i} ≤
      Nat.card {e // endpt e = eV.symm i} + ℓ := by
  rw [Cslib.ForMathlib.Nat.card_subtype_sum]
  refine Nat.add_le_add ?_ ?_
  · exact (Nat.card_congr (eE.symm.subtypeEquiv fun e => by
      simp [eV.eq_symm_apply.symm])).le
  · refine (Nat.card_le_card_of_injective (fun p => p.val.2) ?_).trans (by simp)
    rintro ⟨⟨j₁, b₁⟩, h₁⟩ ⟨⟨j₂, b₂⟩, h₂⟩ hb
    exact Subtype.ext (Prod.ext (hstep (h₁.trans h₂.symm)) hb)

/-- Each vertex of `chainNetwork` has at most `Nat.card (N.Port (eV.symm i)) + 2 * ℓ` ports. -/
private theorem card_port_chainNetwork_le {I V E_edge : Type*} [Finite I] [Finite V]
    [Finite E_edge] {k mE d : ℕ} (ℓ : ℕ) (N : OpenBitNetwork E I V E_edge) (eV : V ≃ Fin (k + 1))
    (eE : E_edge ≃ Fin mE) (B : Module.Basis (Fin d) K E) (π : E →ₗ[K] K) (i : Fin (k + 1)) :
    Nat.card ((chainNetwork ℓ N eV eE B π).Port i) ≤ Nat.card (N.Port (eV.symm i)) + 2 * ℓ := by
  let W := chainNetwork ℓ N eV eE B π
  rw [W.card_port_eq i, N.card_port_eq (eV.symm i)]
  have hsrc := card_chain_fiber_le ℓ eV eE N.src Fin.castSucc (Fin.castSucc_injective k) i
  have htgt := card_chain_fiber_le ℓ eV eE N.tgt Fin.succ (Fin.succ_injective k) i
  have hsite : Nat.card {a // W.site a = i} = Nat.card {a // N.site a = eV.symm i} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun a => by
      simp [W, chainNetwork, eV.eq_symm_apply.symm])
  change Nat.card {e : Fin mE ⊕ (Fin k × Fin ℓ) //
      Sum.elim (fun e => eV (N.src (eE.symm e))) (fun p => p.1.castSucc) e = i} +
    Nat.card {e : Fin mE ⊕ (Fin k × Fin ℓ) //
      Sum.elim (fun e => eV (N.tgt (eE.symm e))) (fun p => p.1.succ) e = i} +
    Nat.card {a // W.site a = i} ≤ _
  omega

/-- Contracting `chainNetwork` applies `π` to the contraction of `N`. -/
private theorem contraction_chainNetwork {I V E_edge : Type*} [Finite I] [Fintype V]
    [Fintype E_edge] [DecidableEq E_edge] {k mE d : ℕ} (ℓ : ℕ) (hd : d ≤ 2 ^ ℓ)
    (N : OpenBitNetwork E I V E_edge) (eV : V ≃ Fin (k + 1)) (eE : E_edge ≃ Fin mE)
    (B : Module.Basis (Fin d) K E) (π : E →ₗ[K] K) (x : I → Bool) :
    (chainNetwork ℓ N eV eE B π).contraction x = π (N.contraction x) := by
  classical
  simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply, chainNetwork]
  rw [map_sum, ← (Equiv.sumArrowEquivProdArrow (Fin mE) (Fin k × Fin ℓ) Bool).symm.sum_comp,
    Fintype.sum_prod_type]
  rw [← (Equiv.arrowCongr eE (Equiv.refl Bool)).sum_comp]
  refine Finset.sum_congr rfl fun α _ => ?_
  let a : Fin (k + 1) → E := fun i => N.tensor (eV.symm i) α x
  have hα : (fun e : E_edge => (Equiv.arrowCongr eE (Equiv.refl Bool) α) (eE e)) = α := by
    funext e
    simp
  have hprod : ∏ v : V, N.tensor v α x = ∏ i : Fin (k + 1), a i :=
    (eV.symm.prod_comp fun v => N.tensor v α x).symm
  rw [hprod, ← one_mul (∏ i, a i), linearMap_mul_prod_eq_sum_chain B π k 1 a]
  rw [← (Equiv.curry (Fin k) (Fin ℓ) Bool).symm.sum_comp]
  symm
  refine Fintype.sum_of_injective (fun c j => encodeBasis hd (c j))
    (fun c₁ c₂ h => funext fun j => encodeBasis_injective hd (congrFun h j)) _ _ ?_ ?_
  · intro β hβ
    have hbad : ∃ j : Fin k, decodeBasis d ℓ (β j) = none := by
      by_contra! hall
      choose c hc using fun j => Option.ne_none_iff_exists'.mp (hall j)
      exact hβ ⟨c, funext fun j => encodeBasis_decodeBasis hd (hc j)⟩
    obtain ⟨j, hj⟩ := hbad
    refine Finset.prod_eq_zero (Finset.mem_univ j.castSucc) ?_
    change chainVertexTensor B π j.castSucc _ β = 0
    simp only [chainVertexTensor, Fin.val_castSucc, j.isLt, ↓reduceDIte, hj]
    cases cur : (if h : 0 < j.val then
      (decodeBasis d ℓ (β ⟨j.val - 1, by omega⟩)).map
        (fun r => B r * N.tensor (eV.symm j.castSucc) _ x)
      else some (N.tensor (eV.symm j.castSucc) _ x)) <;> rfl
  · intro c
    refine Finset.prod_congr rfl fun i _ => ?_
    change chainEntry B π 1 a c i = chainVertexTensor B π i _ (fun j => encodeBasis hd (c j))
    simp only [chainEntry, chainVertexTensor, one_mul, decodeBasis_encodeBasis, Option.map_some,
      Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.curry_symm_apply, hα, a]
    split_ifs <;> rfl

/-- **Finite-extension field descent (Lemma 27.1).** Given a trivalent open bit network over a
finite field extension `E / K` and any `K`-linear functional `π : E →ₗ[K] K` with `π 1 = 1`,
there is a trivalent network over `K` computing `π ∘ N.contraction` whose volume is at most
`448 * (Module.finrank K E) ^ 2 * Nat.card V`. Works in arbitrary characteristic, including when
the characteristic divides `[E : K]`. -/
public theorem exists_field_descent {I V E_edge : Type*} [Finite I] [Fintype V] [Fintype E_edge]
    [DecidableEq E_edge] [Module.Finite K E]
    (N : OpenBitNetwork E I V E_edge) (hN : N.Trivalent)
    (π : E →ₗ[K] K) (hπ : π 1 = 1) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq E')
      (M : OpenBitNetwork K I V' E'), M.Trivalent ∧
      M.volume ≤ 448 * (Module.finrank K E) ^ 2 * Nat.card V ∧
      ∀ x, M.contraction x = π (N.contraction x) := by
  classical
  by_cases hV : IsEmpty V
  · have hI : IsEmpty I := ⟨fun i => hV.false (N.site i)⟩
    have hE : IsEmpty E_edge := ⟨fun e => hV.false (N.src e)⟩
    let M : OpenBitNetwork K I Empty Empty :=
      { src := Empty.elim
        tgt := Empty.elim
        site i := (hI.false i).elim
        tensor v := v.elim
        tensor_congr v := v.elim
        exterior_congr v := v.elim }
    refine ⟨Empty, Empty, inferInstance, inferInstance, inferInstance, M,
      fun v => v.elim, ?_, fun x => ?_⟩
    · simp [volume, Nat.card_of_isEmpty]
    · simp [TensorNetwork.contraction, M, hπ]
  · rw [not_isEmpty_iff] at hV
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := V)).ne'
    let eV : V ≃ Fin (k + 1) := Fintype.equivOfCardEq (by simp [hk])
    let eE : E_edge ≃ Fin (Fintype.card E_edge) := Fintype.equivFin E_edge
    let d := Module.finrank K E
    let B := Module.finBasis K E
    have hdpos : 0 < d := Module.finrank_pos
    let ℓ := Nat.clog 2 d
    have hd : d ≤ 2 ^ ℓ := Nat.le_pow_clog one_lt_two d
    let W := chainNetwork ℓ N eV eE B π
    choose U F _ _ _ D hD hDv hDc using fun i => exists_trivalent_table (W.portTable i)
    let M := W.substitute (fun _ => Equiv.refl _) D
    refine ⟨_, _, inferInstance, inferInstance, inferInstance, M,
      trivalent_substitute W _ D hD, ?_, fun x => ?_⟩
    · have hsub := W.volume_substitute (fun _ => Equiv.refl _) D
      have hpow : 2 ^ ℓ ≤ 2 * d := Nat.pow_clog_le_mul one_lt_two hdpos.ne'
      have hterm (i : Fin (k + 1)) : (D i).volume ≤ 448 * d ^ 2 := by
        have hport : Nat.card (W.Port i) ≤ 3 + 2 * ℓ :=
          (card_port_chainNetwork_le ℓ N eV eE B π i).trans
            (Nat.add_le_add_right (by rw [N.card_port_eq]; exact hN (eV.symm i)) _)
        calc
          (D i).volume ≤ 14 * 2 ^ Nat.card (W.Port i) := hDv i
          _ ≤ 14 * 2 ^ (3 + 2 * ℓ) :=
            Nat.mul_le_mul_left 14 (Nat.pow_le_pow_right (by decide) hport)
          _ = 112 * (2 ^ ℓ) ^ 2 := by rw [pow_add, mul_comm 2 ℓ, pow_mul]; ring
          _ ≤ 112 * (2 * d) ^ 2 := Nat.mul_le_mul_left 112 (Nat.pow_le_pow_left hpow 2)
          _ = 448 * d ^ 2 := by ring
      calc
        M.volume ≤ ∑ i : Fin (k + 1), (D i).volume := Nat.le_trans (Nat.le_add_right ..) hsub.le
        _ ≤ ∑ _ : Fin (k + 1), 448 * d ^ 2 := Finset.sum_le_sum fun i _ => hterm i
        _ = 448 * d ^ 2 * Nat.card V := by simp [Nat.card_eq_fintype_card, hk, mul_comm]
    · rw [contraction_substitute W _ D (fun i α y => by
        simpa only [Equiv.refl_symm, Equiv.refl_apply] using
          (hDc i _).trans (W.portTable_apply i α y))]
      exact contraction_chainNetwork ℓ hd N eV eE B π x

/-- Descend a trivalent open bit network over a finite extension `E / K` whose contraction takes
values in `algebraMap K E` to a trivalent network over `K` with volume at most
`448 * (Module.finrank K E) ^ 2 * Nat.card V`. -/
public theorem exists_field_descent_of_algebraMap {I V E_edge : Type*} [Finite I] [Fintype V]
    [Fintype E_edge] [DecidableEq E_edge] [Module.Finite K E]
    (N : OpenBitNetwork E I V E_edge) (hN : N.Trivalent)
    (target : (I → Bool) → K) (hval : ∀ x, N.contraction x = algebraMap K E (target x)) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq E')
      (M : OpenBitNetwork K I V' E'), M.Trivalent ∧
      M.volume ≤ 448 * (Module.finrank K E) ^ 2 * Nat.card V ∧
      ∀ x, M.contraction x = target x := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective K E))
  have hπ1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ (1 : K)
  obtain ⟨V', E', _, _, _, M, hM, hMv, hMc⟩ := exists_field_descent N hN π hπ1
  refine ⟨V', E', inferInstance, inferInstance, inferInstance, M, hM, hMv, fun x => ?_⟩
  rw [hMc, hval, Algebra.algebraMap_eq_smul_one, map_smul, hπ1, smul_eq_mul, mul_one]

end FieldDescent

end Cslib.Circuits.Frontier.OpenBitNetwork
