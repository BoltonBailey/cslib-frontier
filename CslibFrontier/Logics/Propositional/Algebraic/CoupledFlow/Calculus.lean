/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Characters
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Invariant
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Polynomial calculus on local flow substitutions

Multiply the substituted proof line by the pin indicator, then take phase-weighted
Fourier class sums. Their kernel is stable under every permitted multiplication.
The proof uses `PC.IsProof.mem_of_degree_le` and descends from a cyclotomic extension.

## Main results

* `over_field` excludes bounded-degree refutations when the alphabet size
  is invertible in the coefficient field.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

/-- Fourier form of the invariant step. The class and phase hypotheses need
only hold for the exponents present in the current line. -/
private theorem shift_vanishes {I J K : Type*} [Fintype I] [Finite J] [DecidableEq J] [Field K]
    (cls : I → J) (w f : I → K) (shift : I → I) (hw : ∀ i, w i ≠ 0)
    (hzero : ∀ j, ∑ i with cls i = j, f i * w i = 0)
    (hshift : ∀ i j, f i ≠ 0 → f j ≠ 0 → cls i = cls j →
      cls (shift i) = cls (shift j) ∧ w (shift i) * w j = w i * w (shift j))
    (j : J) : ∑ i with cls (shift i) = j, f i * w (shift i) = 0 := by
  let := Fintype.ofFinite J
  rw [sum_filter, ← sum_fiberwise univ cls]
  refine sum_eq_zero fun c _ => ?_
  by_cases e : ∃ t, cls t = c ∧ f t ≠ 0
  · obtain ⟨t, rfl, hft⟩ := e
    refine mul_right_cancel₀ (hw t) (Eq.trans ?_ (by rw [hzero, zero_mul, zero_mul] :
      (∑ i with cls i = cls t, f i * w i) * (if cls (shift t) = j then w (shift t) else 0) = _))
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    by_cases h : f i = 0
    · simp [h]
    obtain ⟨h₁, h₂⟩ := hshift i t h hft (mem_filter.mp hi).2
    rw [h₁]
    split_ifs <;> simp [mul_assoc, h₂]
  · exact sum_eq_zero fun i hi => by simp [not_not.mp fun h => e ⟨i, (mem_filter.mp hi).2, h⟩]

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

variable {L : Board} {D : ℕ} {S : Finset (V L)} {R K ι : Type*} [CommRing R] [Field K]

open scoped Classical in
private noncomputable def pin (S : Finset (V L)) (z x : Flow L R) : K :=
  if OnPins S (x - z) then 1 else 0

private noncomputable def substAt (S : Finset (V L)) (z : Flow L R) (u : ι → Flow L R → K) :
    MvPolynomial ι K →ₗ[K] (Flow L R → K) where
  toFun p x := pin S z x * eval (fun v => u v x) p
  map_add' p q := by ext; simp [mul_add]
  map_smul' k p := by ext; simp [smul_eq_C_mul, mul_left_comm]

open scoped Classical in
private theorem subst_local {T : Finset (V L)} {z : Flow L R} (u : ι → Flow L R → K)
    {p : MvPolynomial ι K} (h : Depends T (fun x => eval (fun v => u v x) p)) :
    Depends (S ∪ T) (substAt S z u p) := fun x y he => by
  have eq : OnPins S (x - z) ↔ OnPins S (y - z) := by
    simp only [onPins_iff]
    exact forall₂_congr fun i j => forall_congr' fun hij => by
      rw [he i j (hij.imp (mem_union_left T) (mem_union_left T))]
  simp [substAt, pin, eq,
    h x y fun i j hij => he i j (hij.imp (mem_union_right S) (mem_union_right S))]

variable [Fintype R] (χ : AddChar R K)

private theorem local_coeff (hi : Function.Injective χ) (z : Flow L R) (u : ι → Flow L R → K)
    (owner : ι → V L) (hu : ∀ v, Depends {owner v} (u v))
    (p : MvPolynomial ι K) (a : Flow L R) (ha : transform χ (substAt S z u p) a ≠ 0) :
    Local S p.totalDegree a := by
  rw [p.as_sum, map_sum, map_sum, Finset.sum_apply] at ha
  obtain ⟨m, hm, hn⟩ := exists_ne_zero_of_sum_ne_zero ha
  refine ⟨m.support.image owner, card_image_le.trans (le_trans ?_ (le_totalDegree hm)),
    supported χ hi (subst_local u fun x y h => ?_) _ hn⟩
  · simpa [Finsupp.sum] using
      sum_le_sum fun i h => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
  · simp only [eval_monomial]
    congr 1
    refine prod_congr rfl fun v hv => congrArg (· ^ m v) <| hu v x y fun i j hij =>
      h i j (hij.imp (fun e => by simpa only [mem_singleton.mp e] using mem_image_of_mem owner hv)
        (fun e => by simpa only [mem_singleton.mp e] using mem_image_of_mem owner hv))

private theorem shift_local (hi : Function.Injective χ) (z : Flow L R) (u : ι → Flow L R → K)
    (owner : ι → V L) (hu : ∀ v, Depends {owner v} (u v))
    (v : ι) (p : MvPolynomial ι K) (hd : (X v * p).totalDegree ≤ D)
    {a d : Flow L R} (ha : transform χ (substAt S z u p) a ≠ 0)
    (hd' : transform χ (u v) d ≠ 0) : Local S D a ∧ Local S D (d + a) := by
  have hp : p ≠ 0 := fun e => ha (by simp [e])
  rw [totalDegree_mul_of_isDomain (X_ne_zero _) hp, totalDegree_X] at hd
  obtain ⟨T, ht, h⟩ := local_coeff χ hi z u owner hu p a ha
  refine ⟨⟨T, by omega, h⟩, insert (owner v) T, (card_insert_le _ _).trans (by omega),
    fun x y hx hy e => ?_⟩
  simp only [mem_union, mem_insert, not_or] at hx hy
  simp [supported χ hi (hu v) d hd' x y (by simp [hx.2.1]) (by simp [hy.2.1]) e,
    h x y (by simp [hx.1, hx.2.2]) (by simp [hy.1, hy.2.2]) e]

open scoped Classical in
/-- Each input equation may use its own corrected charge. No Fourier or kernel assumptions
are required from the encoding. The character is on the additive alphabet. -/
private theorem pc_lower_bound (hi : Function.Injective χ) (hn : (Fintype.card R : K) ≠ 0)
    (h : Room S D) {b : V L → R} {z : Flow L R} (hz : Near S b z)
    (u : ι → Flow L R → K) (owner : ι → V L) (hu : ∀ v, Depends {owner v} (u v))
    (F : List (MvPolynomial ι K))
    (laws : ∀ p ∈ F, p.totalDegree ≤ D → ∃ T : Finset (V L), #T ≤ D ∧
      Depends T (fun x => eval (fun v => u v x) p) ∧
      ∃ g ∈ L.core (S ∪ T), ∀ x, Valid x → div x = defect b g → OnPins S (x - z) →
        eval (fun v => u v x) p = 0) :
    ¬ PC.RefutableInDegree F D := by
  obtain ⟨w, nw, pw, sw⟩ := phase_rule h (phase χ b) (fun _ => char_nonzero χ _) fun p q => by
    simp [phase, add_mul, sum_add_distrib, AddChar.map_add_eq_mul]
  let P : MvPolynomial ι K →ₗ[K] (Set (Flow L R) → K) :=
    { toFun := fun p j => ∑ i with fiber i = j, transform χ (substAt S z u p) i * w i
      map_add' := fun p q => funext fun j => by simp [add_mul, sum_add_distrib]
      map_smul' := fun t p => funext fun j => by simp [mul_sum, mul_assoc] }
  rintro ⟨ls, hls, h1, hd⟩
  refine absurd (hls.mem_of_degree_le hd (LinearMap.ker P) ?_ ?_ 1 h1) ?_
  · intro p hp hdeg
    obtain ⟨T, ht, he, g, hg, law⟩ := laws p hp hdeg
    obtain ⟨x, hx, dx⟩ := route (S := ∅) (b := b) (by simpa using L.pos)
      (by simp [L.full]) (g := g) (by simp [L.full])
    have vx : Valid x := fun i j e => hx i j (fun a => e a.2.2)
    refine funext fun j => cancel χ hi hn h ht hg vx dx w pw _ (supported χ hi (subst_local u he))
      (fun y => (inversion χ hi hn _ _).trans ?_) j
    exact if e : OnPins S (x + y.val - z) then
      mul_eq_zero_of_right _ (law _ (fun _ _ h => by simp [vx _ _ h, y.property.1 _ _ h])
        (by rw [div_add, dx, y.property.2, add_zero]) e)
    else by simp [substAt, pin, e]
  · refine fun v p hp hdeg => funext fun j => ?_
    change ∑ i with fiber i = j, transform χ (substAt S z u (X v * p)) i * w i = 0
    rw [show substAt S z u (X v * p) = fun x => u v x * substAt S z u p x from
      funext fun x => by simp [substAt, mul_left_comm], weighted_product χ hi hn]
    exact sum_eq_zero fun d hd' => mul_eq_zero_of_right _ <|
      shift_vanishes fiber w _ (d + ·) nw (congrFun hp) (fun i t fi ft =>
        have a := shift_local χ hi z u owner hu v p hdeg fi (mem_filter.mp hd').2
        have c := shift_local χ hi z u owner hu v p hdeg ft (mem_filter.mp hd').2
        sw i t d a.1 c.1 a.2 c.2) j
  · intro hp
    obtain ⟨hv, g, hg, hdiv⟩ := hz
    have hm := mass χ hi h (T := ∅) (by simp) (g := g) (by simpa using hg) hv hdiv w pw
      (transform χ (substAt S z u 1)) (supported χ hi (subst_local (p := 1) u fun _ _ _ => by simp))
    rw [show (∑ i with fiber i = fiber 0, transform χ (substAt S z u 1) i * w i) = 0 from
      congrFun hp (fiber 0), zero_mul] at hm
    simp only [inversion χ hi hn, substAt, LinearMap.coe_mk, AddHom.coe_mk, map_one, mul_one,
      pin, add_sub_cancel_left] at hm
    exact mul_ne_zero (nw 0) (pin_count (S := S) hn) hm

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

variable {L : Board} {D : ℕ} {S : Finset (V L)} {K E ι : Type*} [Field K] [Field E]

private theorem extend_pc (e : K →+* E) {F : List (MvPolynomial ι K)}
    (h : PC.RefutableInDegree F D) :
    PC.RefutableInDegree (F.map (MvPolynomial.map e)) D := by
  obtain ⟨ls, hl, h₁, hd⟩ := h
  have he {t} (ht : PC.IsProof F t) :
      PC.IsProof (F.map (MvPolynomial.map e)) (t.map (MvPolynomial.map e)) := by
    induction ht with
    | nil => exact .nil
    | mem _ hp ih => exact ih.mem (List.mem_map_of_mem hp)
    | linear a b _ hp hq ih =>
      simpa only [List.map_cons, map_add, map_mul, map_C] using
        ih.linear (e a) (e b) (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
    | mulVar v _ hp ih =>
      simpa only [List.map_cons, map_mul, map_X] using ih.mulVar v (List.mem_map_of_mem hp)
  exact ⟨_, he hl, List.mem_map.mpr ⟨1, h₁, map_one _⟩, PC.degree_le_iff.mpr fun p hp =>
    let ⟨q, hq, eq⟩ := List.mem_map.mp hp
    eq ▸ (totalDegree_map_le _ _).trans (PC.degree_le_iff.mp hd q hq)⟩

/-- The encoding interface involves only original, local evaluations. -/
@[expose] public def Laws {r : ℕ} (S : Finset (V L)) (D : ℕ) (b : V L → ZMod r)
    (z : Flow L (ZMod r))
    (u : ι → Flow L (ZMod r) → K) (F : List (MvPolynomial ι K)) :=
  ∀ p ∈ F, ∃ T : Finset (V L), #T ≤ D ∧
    Depends T (fun x => eval (fun v => u v x) p) ∧
    ∃ g ∈ L.core (S ∪ T), ∀ x, Valid x → div x = defect b g → OnPins S (x - z) →
      eval (fun v => u v x) p = 0

public theorem over_field {r : ℕ} [NeZero r] (hr : (r : K) ≠ 0)
    (h : Room S D) {b : V L → ZMod r} {z : Flow L (ZMod r)} (hz : Near S b z)
    (u : ι → Flow L (ZMod r) → K) (owner : ι → V L) (hu : ∀ v, Depends {owner v} (u v))
    (F : List (MvPolynomial ι K)) (laws : Laws S D b z u F) :
    ¬ PC.RefutableInDegree F D := by
  let ψ : AddChar.PrimitiveAddChar (ZMod r) K := AddChar.primitiveZModChar ⟨r, NeZero.pos r⟩ K hr
  let e := algebraMap K (CyclotomicField ψ.n.val K)
  have he : Function.Injective ψ.char := fun x y heq => sub_eq_zero.mp <|
    (ψ.prim.zmod_char_eq_one_iff r _).mp <| by
      rw [AddChar.map_sub_eq_div, heq, div_self (char_nonzero _ _)]
  have hn : (Fintype.card (ZMod r) : CyclotomicField ψ.n.val K) ≠ 0 := fun heq =>
    hr <| e.injective <| by simpa only [ZMod.card, map_natCast, map_zero] using heq
  refine fun ref => pc_lower_bound ψ.char he hn h hz (fun v x => e (u v x)) owner
    (fun v x y eq => congrArg e (hu v x y eq)) _ (fun p hp _ => ?_) (extend_pc e ref)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨T, ht, hd, g, hg, law⟩ := laws q hq
  have ev (x) : eval (fun v => e (u v x)) (MvPolynomial.map e q) = e (eval (fun v => u v x) q) :=
    (map_eval e (fun v => u v x) q).symm
  exact ⟨T, ht, fun x y hy => by simpa only [ev] using congrArg e (hd x y hy),
    g, hg, fun x vx dx pinx => by rw [ev, law x vx dx pinx, map_zero]⟩

end Cslib.Logic.PL.CoupledFlow
