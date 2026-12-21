/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Flow
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.GroupTheory.Coset.Card
import CslibFrontier.Tactic.FinsetCard

/-!
# Local Fourier analysis of corrected flows

A frequency is local when a bounded number of stars covers its support. Equivalent
frequencies differ by a gradient. Normalize the potential on the intact region.
Triple overlap makes the phase independent of the path between representatives.

## Main results

* `coordinates` supplies compatible choices for all local frequencies.
* `cancel` proves vector cancellation from vanishing on a corrected affine space.
* `mass` computes the constant coordinate by averaging over circulations.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

/-- Three zero-normalization regions have a common vertex. -/
private theorem giant_inter {V : Type*} [Fintype V] [DecidableEq V] (A B C : Finset V)
    (a : 2 * Fintype.card V < 3 * #A)
    (b : 2 * Fintype.card V < 3 * #B)
    (c : 2 * Fintype.card V < 3 * #C) : (A ∩ B ∩ C).Nonempty := by
  finset_card

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {D : ℕ} {S : Finset (V L)} {A : Type*} [AddCommGroup A]

/-- An exponent is supported on the pinned stars and at most D extra stars. -/
@[expose] public def Local (S : Finset (V L)) (D : ℕ) (a : Flow L A) : Prop :=
  ∃ T : Finset (V L), #T ≤ D ∧
    ∀ x y, x ∉ S ∪ T → y ∉ S ∪ T → L.edge x y → a x y = 0

/-- The difference of two frequencies is the gradient of a potential along actual arcs. -/
@[expose] public def Grad (a b : Flow L A) (p : V L → A) : Prop :=
  ∀ x y, L.edge x y → b x y - a x y = p x - p y

/-- The potential vanishes on more than two thirds of the board. -/
@[expose] public def Normal (p : V L → A) : Prop :=
  ∃ Z : Finset (V L), 2 * Fintype.card (V L) < 3 * #Z ∧ ∀ x ∈ Z, p x = 0

variable {a b c : Flow L A} {p q r : V L → A}

private theorem Grad.trans (hp : Grad a b p) (hq : Grad b c q) : Grad a c (p + q) :=
  fun i j e => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, ← hp i j e, ← hq i j e, add_comm,
      sub_add_sub_cancel]

private theorem Grad.symm (hp : Grad a b p) : Grad b a (-p) :=
  fun i j e => by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub, hp i j e, neg_sub]

private theorem Grad.ext (hp : Grad a b p) (hq : Grad a b q) {i : V L}
    (hi : p i = q i) : p = q :=
  funext fun j => sub_eq_zero.mp <| by
    simpa [hi] using constant (S := ∅) (by simpa using L.pos) (p - q)
      (fun x y _ _ e => sub_eq_zero.mp <| by
        rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, ← hp x y e, ← hq x y e, sub_self])
      (x := j) (y := i) (by simp [L.full]) (by simp [L.full])

private theorem grad_const_on_core {T : Finset (V L)} (ht : #T < L.cap)
    (ha : ∀ x y, x ∉ T → y ∉ T → L.edge x y → a x y = 0)
    (hb : ∀ x y, x ∉ T → y ∉ T → L.edge x y → b x y = 0)
    (hp : Grad a b p) {x y : V L} (hx : x ∈ L.core T) (hy : y ∈ L.core T) : p x = p y :=
  constant ht p (fun u v hu hv e => sub_eq_zero.mp <| by
    rw [← hp u v e, ha u v (L.away _ _ hu) (L.away _ _ hv) e,
      hb u v (L.away _ _ hu) (L.away _ _ hv) e, sub_self]) hx hy

public theorem normalized (h : Room S D) (ha : Local S D a) (hb : Local S D b)
    (hp : Grad a b p) : ∃ q, Grad a b q ∧ Normal q := by
  obtain ⟨U, hu, au⟩ := ha
  obtain ⟨W, hw, bw⟩ := hb
  have ht : #(S ∪ U ∪ W) < L.cap := lt_of_le_of_lt (by finset_card) h
  have hz : 2 * Fintype.card (V L) < 3 * #(L.core (S ∪ U ∪ W)) := by simpa using L.big _ ht
  obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < #(L.core (S ∪ U ∪ W)))
  have hW : S ∪ W ⊆ S ∪ U ∪ W :=
    union_subset (subset_union_left.trans subset_union_left) subset_union_right
  exact ⟨fun x => p x - p i, fun x y e => by rw [sub_sub_sub_cancel_right, hp x y e],
    L.core (S ∪ U ∪ W), hz, fun x hx => sub_eq_zero.mpr <| grad_const_on_core ht
      (fun u v hu hv => au u v (mt (mem_union_left W) hu) (mt (mem_union_left W) hv))
      (fun u v hu hv => bw u v (mt (hW ·) hu) (mt (hW ·) hv)) hp hx hi⟩

private theorem cocycle (hp : Grad a b p) (hq : Grad b c q) (hr : Grad a c r) :
    Normal p → Normal q → Normal r → p + q = r
  | ⟨P, sp, zp⟩, ⟨Q, sq, zq⟩, ⟨R, sr, zr⟩ => by
    obtain ⟨i, hi⟩ := giant_inter P Q R sp sq sr
    simp only [mem_inter] at hi
    exact (hp.trans hq).ext hr (i := i) (by simp [zp i hi.1.1, zq i hi.1.2, zr i hi.2])

/-- Frequencies that differ from a given frequency by a gradient. -/
@[expose] public def fiber (a : Flow L A) : Set (Flow L A) := { b | ∃ p, Grad a b p }

public theorem fiber_iff : fiber a = fiber b ↔ ∃ p, Grad a b p :=
  ⟨fun h => (Set.ext_iff.mp h b).mpr ⟨0, fun _ _ _ => by simp⟩,
    fun ⟨p, hp⟩ => Set.ext fun _ =>
      ⟨fun ⟨_, ht⟩ => ⟨_, hp.symm.trans ht⟩, fun ⟨_, ht⟩ => ⟨_, hp.trans ht⟩⟩⟩

/-- A common coordinate system for all the local exponents. -/
public theorem coordinates (h : Room S D) :
    ∃ u : Flow L A → V L → A, ∀ a b, Local S D a → Local S D b →
      ∀ p, Grad a b p → Normal p → u a + p = u b := by
  classical
  let pick (C : Set (Flow L A)) := if e : ∃ t, Local S D t ∧ fiber t = C then e.choose else 0
  have data (a : Flow L A) (ha : Local S D a) : ∃ p, Grad (pick (fiber a)) a p ∧ Normal p := by
    have e : ∃ t, Local S D t ∧ fiber t = fiber a := ⟨a, ha, rfl⟩
    rw [show pick (fiber a) = e.choose from dite_eq_left e]
    exact normalized h e.choose_spec.1 ha (fiber_iff.mp e.choose_spec.2).choose_spec
  refine ⟨fun a => if ha : Local S D a then (data a ha).choose else 0, fun a b ha hb p hp np => ?_⟩
  have h₃ : Grad (pick (fiber a)) b (data b hb).choose := by
    rw [congrArg pick (fiber_iff.mpr ⟨p, hp⟩)]
    exact (data b hb).choose_spec.1
  simp only [dite_eq_left ha, dite_eq_left hb]
  exact cocycle (data a ha).choose_spec.1 hp h₃
    (data a ha).choose_spec.2 np (data b hb).choose_spec.2

/-- The phase identity required by `CoupledFlow.shift_vanishes`. -/
public theorem phase_rule {K : Type*} [Field K] (h : Room S D)
    (χ : (V L → A) → K) (hn : ∀ p, χ p ≠ 0) (hm : ∀ p q, χ (p + q) = χ p * χ q) :
    ∃ w : Flow L A → K, (∀ a, w a ≠ 0) ∧
      (∀ a b, Local S D a → Local S D b → ∀ p, Grad a b p → Normal p → w b = w a * χ p) ∧
      ∀ a b d, Local S D a → Local S D b → Local S D (d + a) → Local S D (d + b) →
        fiber a = fiber b → fiber (d + a) = fiber (d + b) ∧
          w (d + a) * w b = w a * w (d + b) := by
  obtain ⟨u, hu⟩ := coordinates (A := A) h
  have hw {a b p} (ha : Local S D a) (hb : Local S D b) (hp : Grad a b p) (np : Normal p) :
      χ (u b) = χ (u a) * χ p := by rw [← hu a b ha hb p hp np, hm]
  refine ⟨fun a => χ (u a), fun _ => hn _, fun _ _ ha hb _ hp np => hw ha hb hp np,
    fun a b d ha hb ha' hb' he => ?_⟩
  obtain ⟨p, hp⟩ := fiber_iff.mp he
  obtain ⟨q, hq, nq⟩ := normalized h ha hb hp
  have hd : Grad (d + a) (d + b) q := fun i j e => by simp [hq i j e]
  exact ⟨fiber_iff.mpr ⟨q, hd⟩, by simp only [hw ha hb hq nq, hw ha' hb' hd nq, mul_left_comm]⟩

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {R : Type*} [CommRing R]

/-- Sum of entrywise products of two label matrices. -/
public def pair (a x : Flow L R) := ∑ i, ∑ j, a i j * x i j

public theorem pair_add (a x y : Flow L R) : pair a (x + y) = pair a x + pair a y := by
  simp [pair, mul_add, sum_add_distrib]

private theorem pair_sub (a x y : Flow L R) : pair a (x - y) = pair a x - pair a y := by
  simp [pair, mul_sub, sum_sub_distrib]

public theorem pair_diff (a b x : Flow L R) : pair (a - b) x = pair a x - pair b x := by
  simp [pair, sub_mul, sum_sub_distrib]

private theorem div_sub (x y : Flow L R) : div (x - y) = div x - div y :=
  funext fun _ => by simp only [div, Pi.sub_apply, sub_sub_sub_comm, sum_sub_distrib]

private theorem Valid.sub {x y : Flow L R} (hx : Valid x) (hy : Valid y) : Valid (x - y) :=
  fun i j h => by simp [hx i j h, hy i j h]

private def unitAt (i j : V L) : Flow L R := Pi.single i (pt j 1)

private theorem read (i j : V L) (x : Flow L R) : pair (unitAt i j) x = x i j := by
  simp [pair, unitAt, pt, Pi.single_apply, ite_apply, ite_mul]

private theorem pair_comm (x y : Flow L R) : pair x y = pair y x := by simp [pair, mul_comm]

open scoped Classical in
private theorem partial_summation {a b x : Flow L R} {p : V L → R} (h : Grad a b p)
    (hx : Valid x) : pair (b - a) x = ∑ i, p i * div x i := by
  rw [show pair (b - a) x = ∑ i, ∑ j, (p i - p j) * x i j from
    sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      if e : L.edge i j then by simp [h i j e] else by simp [hx i j e]]
  simp only [sub_mul, div, mul_sum, mul_sub, sum_sub_distrib]
  rw [sum_comm (f := fun i j => p j * x i j)]

private theorem annihilator (g : V L) (a b : Flow L R) :
    fiber a = fiber b ↔ ∀ x, Valid x → div x = 0 → pair (b - a) x = 0 := by
  refine ⟨fun h x hx hd => (fiber_iff.mp h).elim fun _ hp => by simp [partial_summation hp hx, hd],
    fun h => ?_⟩
  choose f hf df using fun i => transfer (S := ∅) (by simpa using L.pos)
    (i := i) (j := g) (by simp [L.full]) (by simp [L.full]) (1 : R)
  refine fiber_iff.mpr ⟨fun i => pair (b - a) (f i), fun i j e => ?_⟩
  let x : Flow L R := unitAt i j
  have hx : Valid x := fun u v hn => by
    simp only [x, unitAt, pt, Pi.single_apply, ite_apply, Pi.zero_apply]
    split_ifs with hu hv <;> [exact absurd (hu ▸ hv ▸ e) hn; rfl; rfl]
  have dx : div x = pt i 1 - pt j 1 := funext fun v => by
    simp [x, unitAt, div, sum_sub_distrib, pt, Pi.single_apply, ite_apply, sum_ite_irrel]
  have hz := h (x - (f i - f j))
    (hx.sub (Valid.sub (fun _ _ h => hf i _ _ (fun a => h a.2.2))
      (fun _ _ h => hf j _ _ (fun a => h a.2.2))))
    (by rw [div_sub, div_sub, df, df, dx, sub_sub_sub_cancel_right, sub_self])
  simpa only [x, pair_sub, pair_comm _ (unitAt i j), read, sub_eq_zero] using hz

/-- The additive subgroup of valid circulations. -/
@[expose] public def cycles (L : Board) (R : Type*) [CommRing R] : AddSubgroup (Flow L R) where
  carrier := {x | Valid x ∧ div x = 0}
  zero_mem' := ⟨fun _ _ _ => rfl, by ext i; simp [div]⟩
  add_mem' := by
    rintro a b ⟨ha, da⟩ ⟨hb, db⟩
    exact ⟨fun i j h => by simp [ha i j h, hb i j h], by rw [div_add, da, db, add_zero]⟩
  neg_mem' := by
    rintro a ⟨ha, da⟩
    exact ⟨fun i j h => by simp [ha i j h], by
      rw [← zero_sub, div_sub, da, sub_zero]; ext i; simp [div]⟩

variable {K : Type*} [Field K]

public theorem subgroup_size [Fintype R] (h : (Fintype.card R : K) ≠ 0)
    (H : AddSubgroup (Flow L R)) [Fintype H] : (Fintype.card H : K) ≠ 0 := by
  obtain ⟨t, ht⟩ := H.card_addSubgroup_dvd_card
  simp only [Nat.card_eq_fintype_card, Flow, Fintype.card_fun] at ht
  intro hn
  exact pow_ne_zero _ (pow_ne_zero _ h)
    (by simpa only [Nat.cast_pow, Nat.cast_mul, hn, zero_mul] using congrArg (Nat.cast : ℕ → K) ht)

public theorem char_nonzero (χ : AddChar R K) (z : R) : χ z ≠ 0 :=
  fun hz => by simpa [hz] using χ.map_add_eq_mul z (-z)

public theorem orthogonal [Fintype (cycles L R)] (χ : AddChar R K) (hi : Function.Injective χ)
    (g : V L) (a b : Flow L R) [Decidable (fiber a = fiber b)] :
    ∑ y : cycles L R, χ (pair (b - a) y.val) =
      if fiber a = fiber b then (Fintype.card (cycles L R) : K) else 0 := by
  classical
  let ψ : AddChar (cycles L R) K := ⟨fun y => χ (pair (b - a) y.val),
    by simp [pair], fun x y => by simp [pair_add, AddChar.map_add_eq_mul]⟩
  have h : ψ = 0 ↔ fiber a = fiber b := by
    rw [annihilator g]
    exact ⟨fun he x hx hd => hi <| (DFunLike.congr_fun he ⟨x, hx, hd⟩).trans χ.map_zero_eq_one.symm,
      fun he => DFunLike.ext _ _ fun y =>
        (congrArg χ (he _ y.property.1 y.property.2)).trans χ.map_zero_eq_one⟩
  simpa only [ψ, AddChar.coe_mk, h] using ψ.sum_eq_ite

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {D : ℕ} {S T : Finset (V L)} {R K : Type*} [CommRing R] [Field K]

/-- Every arc carrying a nonzero frequency is incident to the given vertex set. -/
@[expose] public def Covers (T : Finset (V L)) (a : Flow L R) :=
  ∀ x y, x ∉ T → y ∉ T → L.edge x y → a x y = 0

/-- Evaluate an additive character on the potential paired with the demands. -/
@[expose] public def phase (χ : AddChar R K) (b p : V L → R) := χ (∑ i, p i * b i)

/-- The normalized pair potential vanishes at the chosen defect. -/
public theorem at_defect (h : Room S D) (ht : #T ≤ D) {g : V L} (hg : g ∈ L.core (S ∪ T))
    {a c : Flow L R} (ha : Covers (S ∪ T) a) (hc : Covers (S ∪ T) c)
    {p : V L → R} (hp : Grad a c p) (np : Normal p) : p g = 0 := by
  obtain ⟨Z, hz, zp⟩ := np
  have hb : #(S ∪ T) < L.cap := lt_of_le_of_lt ((card_union_le S T).trans (by omega)) h
  have hu : 2 * Fintype.card (V L) < 3 * #(L.core (S ∪ T)) := by simpa using L.big _ hb
  obtain ⟨i, hi⟩ := giant_inter _ _ _ hu hu hz
  simp only [mem_inter] at hi
  exact (grad_const_on_core hb ha hc hp hg hi.1.1).trans (zp i hi.2)

public theorem corrected {p b : V L → R} {g : V L} (hp : p g = 0)
    {a c x : Flow L R} (he : Grad a c p) (hx : Valid x) (hd : div x = defect b g) :
    pair (c - a) x = ∑ i, p i * b i := by
  rw [partial_summation he hx, hd]
  exact sum_congr rfl fun i _ => by by_cases e : i = g <;> simp [e, hp, defect, pt]

variable [Fintype R]

open scoped Classical in
private theorem weighted_mass (χ : AddChar R K) (hi : Function.Injective χ)
    (h : Room S D) (ht : #T ≤ D) {g : V L} (hg : g ∈ L.core (S ∪ T))
    {b : V L → R} {x : Flow L R} (hx : Valid x) (hd : div x = defect b g)
    (w : Flow L R → K)
    (hw : ∀ a c, Local S D a → Local S D c → ∀ p, Grad a c p → Normal p →
      w c = w a * phase χ b p)
    (f : Flow L R → K) (hf : ∀ i, f i ≠ 0 → Covers (S ∪ T) i)
    {t : Flow L R} (htc : Covers (S ∪ T) t) :
    ∑ y : cycles L R, w t * χ (-pair t (x + y.val)) * (∑ i, f i * χ (pair i (x + y.val))) =
      (∑ i with fiber i = fiber t, f i * w i) * (Fintype.card (cycles L R) : K) := by
  simp only [mul_sum, sum_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases fi : f i = 0
  · simp [fi]
  have eq (y : cycles L R) : w t * χ (-pair t (x + y.val)) * (f i * χ (pair i (x + y.val))) =
      f i * (w t * χ (pair (i - t) x)) * χ (pair (i - t) y.val) := by
    rw [mul_left_comm (w t * _), mul_assoc (f i), mul_assoc (w t), ← AddChar.map_add_eq_mul,
      neg_add_eq_sub, ← pair_diff, pair_add, AddChar.map_add_eq_mul, mul_assoc, ← mul_assoc (f i)]
  simp_rw [eq, ← mul_sum, orthogonal χ hi g t i]
  by_cases he : fiber t = fiber i
  · obtain ⟨q, hq, nq⟩ := normalized h ⟨T, ht, htc⟩ ⟨T, ht, hf i fi⟩ (fiber_iff.mp he).choose_spec
    rw [ite_eq_left he, ite_eq_left he.symm,
      corrected (at_defect h ht hg htc (hf i fi) hq nq) hq hx hd,
      hw t i ⟨T, ht, htc⟩ ⟨T, ht, hf i fi⟩ q hq nq]
    rfl
  · simp [he, Ne.symm he]

open scoped Classical in
public theorem cancel (χ : AddChar R K) (hi : Function.Injective χ) (hn : (Fintype.card R : K) ≠ 0)
    (h : Room S D) (ht : #T ≤ D) {g : V L} (hg : g ∈ L.core (S ∪ T))
    {b : V L → R} {x : Flow L R} (hx : Valid x) (hd : div x = defect b g)
    (w : Flow L R → K)
    (hw : ∀ a c, Local S D a → Local S D c → ∀ p, Grad a c p → Normal p →
      w c = w a * phase χ b p)
    (f : Flow L R → K) (hf : ∀ i, f i ≠ 0 → Covers (S ∪ T) i)
    (hz : ∀ y : cycles L R, ∑ i, f i * χ (pair i (x + y.val)) = 0)
    (j : Set (Flow L R)) :
    ∑ i with fiber i = j, f i * w i = 0 := by
  by_cases e : ∃ t, fiber t = j ∧ f t ≠ 0
  · obtain ⟨t, rfl, ft⟩ := e
    have hm := weighted_mass χ hi h ht hg hx hd w hw f hf (hf t ft)
    simp only [hz, mul_zero, sum_const_zero] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_right (subgroup_size hn _)
  · exact sum_eq_zero fun i hi =>
      mul_eq_zero_of_left (not_not.mp fun fi => e ⟨i, (mem_filter.mp hi).2, fi⟩) _

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {D : ℕ} {S T : Finset (V L)} {R K : Type*} [CommRing R] [Fintype R] [Field K]

/-- All entries touching a pinned vertex vanish. -/
@[expose] public def OnPins (S : Finset (V L)) (y : Flow L R) : Prop :=
  ∀ i j, i ∈ S ∨ j ∈ S → y i j = 0

/-- Circulations that leave all pinned stars unchanged. -/
@[expose] public def pinnedCycles (S : Finset (V L)) (R : Type*) [CommRing R]
    : AddSubgroup (Flow L R) :=
  cycles L R ⊓
    { carrier := {x | OnPins S x}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun {a b} (ha : OnPins S a) (hb : OnPins S b) i j h =>
        by simp [ha i j h, hb i j h]
      neg_mem' := fun {a} (ha : OnPins S a) i j h => by simp [ha i j h] }

/-- View a circulation fixing the pins as an element of the corresponding subgroup. -/
public def pinEquiv (S : Finset (V L)) (R : Type*) [CommRing R]
    : {y : cycles L R // OnPins S y.val} ≃ pinnedCycles S R :=
    { toFun := fun y => ⟨y.val.val, y.val.property, y.property⟩
      invFun := fun y => ⟨⟨y.val, y.property.1⟩, y.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open scoped Classical in
public theorem pin_count (hn : (Fintype.card R : K) ≠ 0) :
    (∑ y : cycles L R, if OnPins S y.val then (1 : K) else 0) ≠ 0 := by
  rw [sum_boole, ← Fintype.card_subtype, Fintype.card_congr (pinEquiv S R)]
  exact subgroup_size hn _

/-- Evaluate a finite character expansion. -/
@[expose] public def value (χ : AddChar R K) (f : Flow L R → K) (x : Flow L R) :=
  ∑ i, f i * χ (pair i x)

open scoped Classical in
public theorem mass (χ : AddChar R K) (hi : Function.Injective χ)
    (h : Room S D) (ht : #T ≤ D) {g : V L} (hg : g ∈ L.core (S ∪ T))
    {b : V L → R} {x : Flow L R} (hx : Valid x) (hd : div x = defect b g)
    (w : Flow L R → K)
    (hw : ∀ a c, Local S D a → Local S D c → ∀ p, Grad a c p → Normal p →
      w c = w a * phase χ b p)
    (f : Flow L R → K) (hf : ∀ i, f i ≠ 0 → Covers (S ∪ T) i) :
    w 0 * ∑ y : cycles L R, value χ f (x + y.val) =
      (∑ i with fiber i = fiber 0, f i * w i) * (Fintype.card (cycles L R) : K) := by
  simpa [value, pair, ← mul_sum] using
    weighted_mass χ hi h ht hg hx hd w hw f hf (t := 0) (fun _ _ _ _ _ => rfl)

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {R K : Type*} [CommRing R] [Field K]

/-- The function sees only entries incident to the specified vertices. -/
@[expose] public def Depends (S : Finset (V L)) (f : Flow L R → K) :=
  ∀ x y, (∀ i j, i ∈ S ∨ j ∈ S → x i j = y i j) → f x = f y

variable [Fintype R] (χ : AddChar R K)

/-- Normalized Fourier coefficients for a matrix alphabet and an additive character. -/
public noncomputable def transform : (Flow L R → K) →ₗ[K] (Flow L R → K) where
  toFun f a := (∑ x, f x * χ (-pair a x)) / (Fintype.card (Flow L R) : K)
  map_add' f g := by ext; simp [add_mul, sum_add_distrib, add_div]
  map_smul' k f := by ext; simp [mul_assoc, ← mul_sum, mul_div_assoc]

open scoped Classical in
private theorem full_orth (hi : Function.Injective χ) (x y : Flow L R) :
    ∑ a, χ (pair a (x - y)) = if x = y then (Fintype.card (Flow L R) : K) else 0 := by
  let ψ : AddChar (Flow L R) K := ⟨fun a => χ (pair a (x - y)), by simp [pair],
    fun a b => by rw [pair_comm, pair_add, AddChar.map_add_eq_mul, pair_comm _ a, pair_comm _ b]⟩
  have he : ψ = 0 ↔ x = y :=
    ⟨fun h => funext fun i => funext fun j => sub_eq_zero.mp <| by
        simpa only [read, Pi.sub_apply] using
          hi ((DFunLike.congr_fun h (unitAt i j)).trans χ.map_zero_eq_one.symm),
      fun h => DFunLike.ext _ _ fun a => by simp [ψ, h, pair]⟩
  simpa only [ψ, AddChar.coe_mk, he] using ψ.sum_eq_ite

public theorem inversion (hi : Function.Injective χ) (hn : (Fintype.card R : K) ≠ 0)
    (f : Flow L R → K) (x : Flow L R) : value χ (transform χ f) x = f x := by
  have nz : (Fintype.card (Flow L R) : K) ≠ 0 := by
    simpa [Flow] using pow_ne_zero (Fintype.card (V L)) (pow_ne_zero (Fintype.card (V L)) hn)
  simp only [value, transform, LinearMap.coe_mk, AddHom.coe_mk, div_mul_eq_mul_div, sum_mul,
    mul_assoc]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, div_eq_iff nz, sum_comm]
  simp [← AddChar.map_add_eq_mul, neg_add_eq_sub, ← pair_sub, ← mul_sum, full_orth χ hi, mul_ite]

public theorem supported (hi : Function.Injective χ) {S : Finset (V L)} {f : Flow L R → K}
    (hf : Depends S f) (a : Flow L R) (ha : transform χ f a ≠ 0) : Covers S a := by
  intro i j h₁ h₂ _
  have eq (x) : f (unitAt i j + x) = f x := hf _ _ fun v w h => h.elim
    (fun hv => by simp [unitAt, show v ≠ i from fun e => h₁ (e ▸ hv)])
    (fun hw => by
      simp [unitAt, pt, Pi.single_apply, ite_apply, show w ≠ j from fun e => h₂ (e ▸ hw)])
  have hz : χ (-a i j) * transform χ f a = 1 * transform χ f a := by
    simp only [one_mul, transform, LinearMap.coe_mk, AddHom.coe_mk, ← mul_div_assoc, mul_sum]
    refine congrArg (· / _) <| (sum_congr rfl fun x _ => ?_).trans
      (Equiv.sum_comp (Equiv.addLeft (unitAt i j)) fun x => f x * χ (-pair a x))
    rw [Equiv.coe_addLeft, eq, pair_add, pair_comm a (unitAt i j), read, neg_add,
      AddChar.map_add_eq_mul, mul_left_comm]
  exact neg_eq_zero.mp (hi ((mul_right_cancel₀ ha hz).trans χ.map_zero_eq_one.symm))

private theorem convolution (hi : Function.Injective χ) (hn : (Fintype.card R : K) ≠ 0)
    (u f : Flow L R → K) (i : Flow L R) :
    transform χ (fun x => u x * f x) i =
      ∑ a, transform χ u a * transform χ f (i - a) := by
  have hs : (fun x => u x * f x) = fun x => value χ (transform χ u) x * f x :=
    funext fun x => congrArg (· * f x) (inversion χ hi hn u x).symm
  rw [hs]
  change (∑ x, value χ (transform χ u) x * f x * χ (-pair i x)) / _ =
    ∑ a, transform χ u a * ((∑ x, f x * χ (-pair (i - a) x)) / _)
  simp only [value, sum_mul, div_eq_mul_inv, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  rw [pair_diff, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ac_rfl

open scoped Classical in
public theorem weighted_product (hi : Function.Injective χ) (hn : (Fintype.card R : K) ≠ 0)
    (u f w : Flow L R → K) (j : Set (Flow L R)) :
    ∑ i with fiber i = j, transform χ (fun x => u x * f x) i * w i =
    ∑ a ∈ univ.filter (fun a => transform χ u a ≠ 0), transform χ u a *
      ∑ i with fiber (a + i) = j, transform χ f i * w (a + i) := by
  simp only [convolution χ hi hn, sum_mul]
  rw [sum_comm, sum_filter (fun a => transform χ u a ≠ 0)]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : transform χ u a = 0
  · simp [ha]
  rw [ite_eq_left ha, mul_sum, sum_filter, sum_filter]
  exact (Fintype.sum_equiv (Equiv.addLeft a) _ _ fun i => by simp [mul_assoc]).symm

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {D : ℕ} {S : Finset (V L)} {R K ι : Type*} [CommRing R] [Field K]

public theorem onPins_iff (S : Finset (V L)) (z x : Flow L R) :
    OnPins S (x - z) ↔ ∀ i j, i ∈ S ∨ j ∈ S → x i j = z i j := by
  simp [OnPins, sub_eq_zero]

end Cslib.Logic.PL.CoupledFlow
