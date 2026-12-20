/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Closure
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Signals
import CslibFrontier.Foundations.GroupTheory.Perm.FiberCycles
import CslibFrontier.Foundations.LinearAlgebra.Matrix.RectPermanent
import Mathlib.Tactic.Linarith

/-!
# Real-linear regularization of ternary exact-one equations

Triplicate each row, replacing every occurrence of each symbol by three ports.
Two partitions of these ports into triples share the same local equality gadget.
In the first partition each triple comes from one occurrence. In the second,
move the third port by a cyclic permutation within each symbol. This forces
all occurrences to agree already over the reals, and allows repeated entries.

## Main results

* `realize` preserves local interpretations and recovers the original
  linear equations on representative ports.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

namespace Ports

open Cslib.ForMathlib.Equiv.Perm

private abbrev Slot := Bool × Fin 3
private abbrev Aux := Fin 3 ⊕ Bool

/-- The front three rows each have one port, one spoke and the front hub.
The back three use distinct pairs of spokes and the back hub. -/
private def gadget : Aux → Finset Slot
  | .inl j => {(false, j), (true, j + 1), (true, j + 2)}
  | .inr b => {(b, 0), (b, 1), (b, 2)}

private theorem gadget_size : ∀ i, #(gadget i) = 3 := by decide

private theorem gadget_inj : Function.Injective gadget := by
  change ∀ i j, gadget i = gadget j → i = j
  decide

private theorem front_mem : ∀ j i, (false, j) ∈ gadget i ↔ i = .inl j ∨ i = .inr false := by
  decide

private theorem back_mem : ∀ j i, (true, j) ∈ gadget i ↔
    i = .inl (j + 1) ∨ i = .inl (j + 2) ∨ i = .inr true := by
  decide

variable {R : Type}

private abbrev Occ (R : Type) := R × Fin 3
private abbrev Bundle (R : Type) := Occ R × Bool
private abbrev Column (R : Type) := (Occ R × Fin 3) ⊕ (Bundle R × Aux)
private abbrev Label (R : Type) := (R × Fin 3) ⊕ (Bundle R × Slot)

private abbrev internal (g : Bundle R) (i : Slot) : Label R := .inr (g, i)
private def port (u : Occ R) (i : Fin 3) : Column R := .inl (u, i)
private def aux (g : Bundle R) (i : Aux) : Column R := .inr (g, i)

variable (σ : Equiv.Perm (Occ R))

private def shift (b : Bool) (i : Fin 3) : Equiv.Perm (Occ R) :=
  if b ∧ i = 2 then σ else Equiv.refl _

open scoped Classical in
private noncomputable def support : Column R → Finset (Label R)
  | .inl (u, i) => {.inl (u.1, i), internal (u, false) (false, i),
      internal (shift σ true i u, true) (false, i)}
  | .inr (g, i) => (gadget i).image (internal g)

open scoped Classical in
private theorem uniform (i) : #(support σ i) = 3 := by
  rcases i with ⟨u, i⟩ | ⟨g, i⟩
  · simp [support, internal]
  · rw [support, card_image_of_injective _ (show Function.Injective (internal g) from
      fun _ _ h => congrArg Prod.snd (Sum.inr.inj h))]
    exact gadget_size _

open scoped Classical in
private theorem port_inc (u : Occ R) (i : Fin 3) (g : Bundle R) (j : Fin 3) :
    internal g (false, j) ∈ support σ (port u i) ↔
      (u, i) = ((shift σ g.2 j).symm g.1, j) := by
  obtain ⟨v, _|_⟩ := g
  · simp [support, internal, port, shift, eq_comm]
  · simp only [port, support, internal, mem_insert, mem_singleton, reduceCtorEq, false_or,
      Sum.inr.injEq, Prod.mk.injEq, Bool.true_eq_false, and_false, and_true]
    grind [Equiv.eq_symm_apply]

open scoped Classical in
private theorem aux_inc (h : Bundle R) (i : Aux) (g : Bundle R) (k : Slot) :
    internal g k ∈ support σ (aux h i) ↔ h = g ∧ k ∈ gadget i := by
  simp [aux, support, internal, and_assoc, and_comm]

open scoped Classical in
private theorem simple : Function.Injective (support σ) := by
  rintro (⟨u, i⟩|⟨g, i⟩) (⟨v, j⟩|⟨h, j⟩) eq
  · have mem : internal (u, false) (false, i) ∈ support σ (port v j) :=
      eq ▸ (by simp [support] : internal (u, false) (false, i) ∈ support σ (.inl (u, i)))
    exact congrArg Sum.inl (show (v, j) = (u, i) by
      simpa [shift] using (port_inc σ _ _ _ _).mp mem).symm
  · have mem : Sum.inl (u.1, i) ∈ support σ (.inr (h, j)) := eq ▸ (by simp [support])
    simp [support, internal] at mem
  · have mem : Sum.inl (v.1, j) ∈ support σ (.inr (g, i)) := eq.symm ▸ (by simp [support])
    simp [support, internal] at mem
  · have iff (k) : k ∈ gadget i ↔ h = g ∧ k ∈ gadget j := by
      rw [← aux_inc σ h j g k, aux, ← eq]
      simpa [aux] using (aux_inc σ g i g k).symm
    obtain ⟨k, hk⟩ := card_pos.mp (show 0 < #(gadget i) by rw [gadget_size]; decide)
    obtain rfl := ((iff k).mp hk).1
    have e : gadget i = gadget j := by ext a; simpa using iff a
    rw [gadget_inj e]

variable [Fintype R]

open scoped Classical in
private theorem outer (r : R) (i : Fin 3) :
    incidentAt (support σ) (.inl (r, i)) = {port (r, 0) i, port (r, 1) i, port (r, 2) i} := by
  ext c
  rw [at_iff]
  rcases c with ⟨⟨s, j⟩, k⟩ | ⟨g, a⟩
  · have : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2) j
    rcases this with rfl | rfl | rfl <;> simp [port, support, internal, eq_comm]
  · simp [port, support, internal]

private def plug (g : Bundle R) (j : Fin 3) :=
  port ((shift σ g.2 j).symm g.1) j

open scoped Classical in
private theorem front (g : Bundle R) (j : Fin 3) :
    incidentAt (support σ) (internal g (false, j)) =
      {plug σ g j, aux g (.inl j), aux g (.inr false)} := by
  ext c
  rw [at_iff]
  rcases c with ⟨u, i⟩ | ⟨h, i⟩
  · simpa [plug, port, aux] using port_inc σ u i g j
  · simpa [aux, plug, port, front_mem, and_or_left] using aux_inc σ h i g (false, j)

open scoped Classical in
private theorem back (g : Bundle R) (j : Fin 3) :
    incidentAt (support σ) (internal g (true, j)) =
      {aux g (.inl (j + 1)), aux g (.inl (j + 2)), aux g (.inr true)} := by
  ext c
  rw [at_iff]
  rcases c with ⟨u, i⟩ | ⟨h, i⟩
  · simp [internal, support, aux]
  · simpa [aux, back_mem, and_or_left] using aux_inc σ h i g (true, j)

open scoped Classical in
private theorem cubic : Cubic (support σ) := by
  refine ⟨simple σ, uniform σ, ?_⟩
  rintro (⟨r, i⟩|⟨g, ⟨_|_, i⟩⟩) _
  · rw [outer]
    simp [port]
  · rw [front]
    simp [plug, port, aux]
  · rw [back]
    simp [aux]

private def origin : Column R → Occ R
  | .inl (u, _) => u
  | .inr ((u, _), _) => u

private def reads (a : Occ R → Bool) : Column R → Bool
  | .inl (u, _) => a u
  | .inr (_, .inl _) => false
  | .inr ((u, _), .inr false) => !(a u)
  | .inr (_, .inr true) => true

omit [Fintype R] in
private theorem reads_eq (a b : Occ R → Bool) (x : Column R)
    (h : a (origin x) = b (origin x)) : reads a x = reads b x := by
  rcases x with ⟨_, _⟩ | ⟨⟨_, _⟩, _ | (_ | _)⟩ <;> first | exact h | exact congrArg not h | rfl

omit [Fintype R] in
private theorem reads_plug (a : Occ R → Bool) (ha : ∀ u, a (σ u) = a u)
    (g : Bundle R) (j : Fin 3) : reads a (plug σ g j) = a g.1 := by
  simp only [plug, port, reads, shift]
  split
  · exact (show a g.1 = _ by simpa using ha (σ.symm g.1)).symm
  · rfl

private theorem local_correct (a : Occ R → Bool) (ha : ∀ u, a (σ u) = a u)
    (Q : Occ R → Prop) (h : ∀ r, (∀ j, Q (r, j)) →
      (a (r, 0)).toNat + (a (r, 1)).toNat + (a (r, 2)).toNat = 1)
    (l : Label R) (hq : ∀ i ∈ incidentAt (support σ) l, Q (origin i)) :
    tally (incidentAt (support σ) l) (reads a) = 1 := by
  classical
  rcases l with ⟨r, j⟩ | ⟨⟨u, b⟩, ⟨_|_, j⟩⟩
  · rw [outer] at hq ⊢
    have hh := h r (fun i => hq (port (r, i) j) (by
      have : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2) i
      rcases this with rfl | rfl | rfl <;> simp))
    rw [tally, card_filter]
    simpa [-sum_boole, Bool.toNat, port, reads, add_assoc] using! hh
  · rw [front, tally, card_filter]
    have eq := reads_plug σ a ha (u, b) j
    simp only [plug, port, reads] at eq
    cases hv : a u <;> simp [-sum_boole, plug, port, aux, eq, reads, hv]
  · rw [back, tally, card_filter]
    simp [-sum_boole, aux, reads]

private theorem triple (x : Column R → ℝ)
    (hx : ∀ l, (incidentAt (support σ) l).Nonempty →
      ∑ i ∈ incidentAt (support σ) l, x i = 1) (g : Bundle R) :
    x (plug σ g 0) = x (plug σ g 1) ∧ x (plug σ g 0) = x (plug σ g 2) := by
  have hf (j : Fin 3) : x (plug σ g j) + (x (aux g (.inl j)) + x (aux g (.inr false))) = 1 := by
    have e := hx (internal g (false, j)) (by rw [front]; simp)
    rw [front] at e
    simpa [plug, port, aux] using e
  have hb (j : Fin 3) :
      x (aux g (.inl (j + 1))) + (x (aux g (.inl (j + 2))) + x (aux g (.inr true))) = 1 := by
    have e := hx (internal g (true, j)) (by rw [back]; simp)
    rw [back] at e
    simpa [aux] using e
  have h₀ := hb 0
  have h₁ := hb 1
  have h₂ := hb 2
  norm_num at h₀ h₁ h₂
  constructor <;> linarith [hf 0, hf 1, hf 2]

private theorem constant_read (x : Column R → ℝ)
    (hx : ∀ l, (incidentAt (support σ) l).Nonempty →
      ∑ i ∈ incidentAt (support σ) l, x i = 1) (u : Occ R) :
    x (port (σ u) 0) = x (port u 0) := by
  have a := (triple σ x hx (σ u, true)).2
  have b := (triple σ x hx (u, false)).2
  simp only [plug, shift, and_true, true_and, false_and, Bool.false_eq_true, ite_false, ite_true,
    Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.refl_apply,
    show (0 : Fin 3) ≠ 2 by decide] at a b
  exact a.trans b.symm

open scoped Classical in
private noncomputable def rep {B : Type} (f : Occ R → B) (v : B) : Option (Column R) :=
  Function.extend f (fun i => some (port i 0)) (fun _ => none) v

private theorem recover {B : Type} (f : Occ R → B)
    (hc : ∀ i j, σ.SameCycle i j ↔ f i = f j)
    (x : Column R → ℝ) (hx : ∀ l, (incidentAt (support σ) l).Nonempty →
      ∑ i ∈ incidentAt (support σ) l, x i = 1) (r : R) :
    (rep f (f (r, 0))).elim 0 x + (rep f (f (r, 1))).elim 0 x +
      (rep f (f (r, 2))).elim 0 x = 1 := by
  classical
  have h (u : Occ R) : (rep f (f u)).elim 0 x = x (port u 0) := by
    rw [rep, Function.apply_extend (fun o : Option (Column R) => o.elim 0 x)]
    exact Function.FactorsThrough.extend_apply (fun a b hab =>
      apply_eq_of_sameCycle (f := fun i => x (port i 0)) (constant_read σ x hx)
        ((hc a b).2 hab)) _ u
  rw [h, h, h]
  have he := hx (.inl (r, 0)) (by rw [outer]; simp)
  rw [outer] at he
  simpa [port, add_assoc] using he

private theorem box {B I J : Type} [Fintype I] (p : B → Option I)
    {H : I → Finset J} {x : I → ℝ} (hx : x ∈ relaxation H) (i : B) :
    0 ≤ (p i).elim 0 x ∧ (p i).elim 0 x ≤ 1 := by
  cases p i with
  | none => simp
  | some t => exact hx.1 t

private theorem round {B I J : Type} [Fintype I] (p : B → Option I)
    {H : I → Finset J} {x : I → ℝ} (hx : x ∈ roundCG (relaxation H)) (u v : B)
    (h : ∀ y ∈ relaxation H, (p u).elim 0 y + (p u).elim 0 y + (p v).elim 0 y = 1) :
    (p u).elim 0 x = 0 := by
  refine le_antisymm ?_ (box p hx.1 u).1
  have t := hx.2 _ ((LinearZ.coord u).pull p) 2 1 0 (by decide) (by decide) (by
    intro y hy
    norm_num
    linarith [h y hy, (box p hy v).1])
  simpa using t

end Ports

open Ports

/-- Original construction. A system with three positions per equation, allowing repeated
symbols, gives 39 distinct triples per equation with degree three at each used label.
All new bits have one original owner and preserve local correctness. The original equations
hold on representative ports of the first CG closure. A symbol repeated in the first two
positions of any row is forced to zero. -/
public theorem realize {B R : Type} [Fintype R] {L : Board} {k q : ℕ}
    (M : View (V L) (State L k q)) (f : R → Fin 3 → B) (o : B → V L)
    (b : State L k q → B → Bool)
    (loc : ∀ i w w', M.see (o i) w = M.see (o i) w' → b w i = b w' i)
    (ok : ∀ r w, (∀ j, M.good (o (f r j)) w) →
      (b w (f r 0)).toNat + (b w (f r 1)).toNat + (b w (f r 2)).toNat = 1) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J) (rep : B → Option I),
      Fintype.card I = 39 * Fintype.card R ∧ Cubic H ∧ Nonempty (Encoding M H) ∧
      ∀ x ∈ roundCG (relaxation H), let a := fun i => (rep i).elim 0 x
        (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ (∀ r, a (f r 0) + a (f r 1) + a (f r 2) = 1) ∧
          ∀ r, f r 0 = f r 1 → a (f r 0) = 0 := by
  let v : Occ R → B := fun i => f i.1 i.2
  obtain ⟨σ, hc⟩ := Cslib.ForMathlib.Equiv.Perm.exists_perm_fibers v
  have hf (u : Occ R) : v (σ u) = v u := ((hc _ _).1 (Equiv.Perm.sameCycle_apply_right.2 .rfl)).symm
  refine ⟨Column R, Label R, inferInstance, support σ, rep v, ?_, cubic σ,
    ⟨⟨o ∘ v ∘ origin, fun w => reads (b w ∘ v), ?_, ?_⟩⟩, ?_⟩
  · simp only [Column, Bundle, Occ, Aux, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    omega
  · exact fun i w w' he => reads_eq _ _ _ (loc _ _ _ he)
  · intro l _ w
    exact local_correct σ _ (fun u => congrArg (b w) (hf u))
      (fun i => M.good (o (v i)) w) (fun r => ok r w) l
  · intro x hx
    refine ⟨box _ hx.1, recover σ v hc x hx.1.2, fun r he => ?_⟩
    apply Ports.round _ hx _ (f r 2)
    intro y hy
    have e := recover σ v hc y hy.2 r
    simp only [v, ← he] at e
    exact e

end Cslib.Logic.PL.CoupledFlow
