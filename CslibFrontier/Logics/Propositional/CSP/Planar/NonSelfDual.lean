/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Planar.RelationMinor
import CslibFrontier.Foundations.BooleanAnalysis.OddForm
import CslibFrontier.Logics.Propositional.CSP.Affine
import Mathlib.Algebra.BigOperators.Fin

/-!
# Ordered minors for nonselfdual Boolean languages

The arbitrary-arity parity and majority minor arguments are an original reconstruction of the
expressibility argument omitted after Lemma 4 of
[DvorakKupec2015], printed pp. 438–439. They are not attributed to a printed proof of that lemma.
All relations use the existing `CSP.booleanRelation`/`IsPolymorphism` interface. Traces preserve
survivor order. These are finite semantic constructions; geometric realization, native reduction,
runtime and planar hardness are separate obligations.

## Main results

* `Cslib.Logic.PL.CSP.RelationMinor.exists_majority_minor`: a normalized ternary majority failure.
* `Cslib.Logic.PL.CSP.RelationMinor.exists_binary_parity_minor`: a binary parity failure.
* `Cslib.Logic.PL.CSP.RelationMinor.exists_nand_trace`: an actual ordered trace to NAND.
-/

public section

namespace Cslib.Logic.PL.CSP.RelationMinor

open Cslib.BitString

variable {m n : ℕ}

/-- Translation commutation lets a minimum failure be normalized to a missing zero tuple.
Every smaller minor, including every projection and cofactor, preserves the operation. -/
private theorem exists_normalized_minimal_failure {R : Set (Fin m → Bool)} {k : ℕ}
    {f : (Fin k → Bool) → Bool}
    (htranslate : ∀ (a : Fin k → Bool) b, f (fun j => a j + b) = f a + b)
    (h : ¬IsPolymorphism f R) :
    ∃ (n : ℕ) (S : Set (Fin n → Bool)), Nonempty (Trace R S) ∧
      (0 : Fin n → Bool) ∉ S ∧ ¬IsPolymorphism f S ∧
      (∃ a : Fin k → Fin n → Bool, (∀ j, a j ∈ S) ∧
        (fun i => f (fun j => a j i)) = 0) ∧
      ∀ (l : ℕ) (T : Set (Fin l → Bool)), Nonempty (Trace S T) → l < n → IsPolymorphism f T := by
  classical
  let P (n : ℕ) := ∃ S : Set (Fin n → Bool), Nonempty (Trace R S) ∧ ¬IsPolymorphism f S
  obtain ⟨n, ⟨S, ⟨trace⟩, hS⟩, hmin⟩ : ∃ n, P n ∧ ∀ l < n, ¬P l :=
    ⟨Nat.find ⟨m, R, ⟨.refl⟩, h⟩, Nat.find_spec _, fun _ => Nat.find_min _⟩
  obtain ⟨a, ha, hout⟩ :
      ∃ a : Fin k → Fin n → Bool, (∀ j, a j ∈ S) ∧ (fun i => f (fun j => a j i)) ∉ S := by
    simpa [IsPolymorphism] using hS
  let t : Fin n → Bool := fun i => f (fun j => a j i)
  have hin (j : Fin k) : a j + t ∈ twist S t := by
    simpa [twist, add_assoc, show t + t = 0 from funext fun _ => BooleanRing.add_self _] using ha j
  have hz : (0 : Fin n → Bool) ∉ twist S t := by simpa [twist, t] using hout
  have ho : (fun i => f (fun j => (a j + t) i)) = 0 :=
    funext fun i => (htranslate (fun j => a j i) (t i)).trans (BooleanRing.add_self _)
  exact ⟨n, twist S t, ⟨trace.translate t⟩, hz, fun hT => hz (ho ▸ hT _ hin), ⟨_, hin, ho⟩,
    fun l U ⟨tail⟩ hl => by_contra fun hU => hmin l hl ⟨U, ⟨(trace.translate t).trans tail⟩, hU⟩⟩

/-- Every relation of arity at most one is preserved by ternary parity, including empty
and nullary relations. -/
theorem parity_preserves_of_arity_le_one {R : Set (Fin n → Bool)} (hn : n ≤ 1) :
    IsPolymorphism (Cslib.parity 3) R := fun a ha =>
  let ⟨j, hj⟩ := (by decide : ∀ (k : Fin 2) (a : Fin 3 → Fin k → Bool),
    ∃ j, (fun i => Cslib.parity 3 (fun r => a r i)) = a j) ⟨n, by omega⟩ a
  hj ▸ ha j

/-- Every relation of arity at most two is majority-preserved, including empty and nullary
relations. The finite check concerns the operation's two-coordinate selector law only. -/
theorem majority_preserves_of_arity_le_two {R : Set (Fin n → Bool)} (hn : n ≤ 2) :
    IsPolymorphism (Cslib.majority 3) R := fun a ha =>
  let ⟨j, hj⟩ := (by decide : ∀ (k : Fin 3) (a : Fin 3 → Fin k → Bool),
    ∃ j, (fun i => Cslib.majority 3 (fun r => a r i)) = a j) ⟨n, by omega⟩ a
  hj ▸ ha j

/-- If a projected zero output is forced by closure, its unique feasible lift is the unit
at the deleted port. This works for any operation fixing the constant zero input. -/
theorem units_of_projection_closure {R : Set (Fin (n + 1) → Bool)} {k : ℕ}
    {f : (Fin k → Bool) → Bool} (hz : (0 : Fin (n + 1) → Bool) ∉ R)
    (a : Fin k → Fin (n + 1) → Bool) (ha : ∀ j, a j ∈ R)
    (hout : (fun i => f (fun j => a j i)) = 0)
    (hp : ∀ j, IsPolymorphism f (project R j)) :
    ∀ j, Pi.single j true ∈ R := fun j => by
  have he : (fun i => f (fun k => j.removeNth (a k) i)) = 0 := congrArg j.removeNth hout
  exact single_mem_of_zero_mem_project hz j <|
    he ▸ hp j (fun k => j.removeNth (a k)) fun k => remove_mem_project (ha k) j

/-- Cofactor closure applied to tuples sharing the pinned bit, lifted back to the original
relation. The operation must fix that constant bit. -/
theorem mem_of_cofactor_closure {R : Set (Fin (n + 1) → Bool)} {k : ℕ}
    {f : (Fin k → Bool) → Bool} {j : Fin (n + 1)} {b : Bool}
    (hf : f (fun _ => b) = b) (h : IsPolymorphism f (cofactor R j b))
    (a : Fin k → Fin (n + 1) → Bool) (ha : ∀ i, a i ∈ R)
    (hb : ∀ i, a i j = b) : (fun i => f (fun k => a k i)) ∈ R := by
  have hout : j.insertNth b (fun i => f (fun k => j.removeNth (a k) i)) ∈ R :=
    h (fun i => j.removeNth (a i)) fun i => hb i ▸ remove_mem_cofactor (ha i) j
  exact (Fin.eq_insertNth_iff (g := fun i => f (a · i))).mpr ⟨funext hb ▸ hf, rfl⟩ |>.symm ▸ hout

/-- A majority failure has an actual ordered ternary minor containing the three units and
missing zero. This original reconstruction works at every starting arity; it assumes neither
pins as language symbols nor a minor oracle. Interpreting cofactors as gadgets still needs pins. -/
theorem exists_majority_minor {R : Set (Fin m → Bool)}
    (h : ¬IsPolymorphism (Cslib.majority 3) R) :
    ∃ S : Set (Fin 3 → Bool), Nonempty (Trace R S) ∧
      (0 : Fin 3 → Bool) ∉ S ∧ (∀ i, Pi.single i true ∈ S) := by
  obtain ⟨n, S, trace, hz, hb, ⟨a, ha, ho⟩, hmin⟩ :=
    exists_normalized_minimal_failure (by decide) h
  match n with
  | 0 | 1 | 2 => exact absurd (majority_preserves_of_arity_le_two (by omega)) hb
  | 3 => exact ⟨S, trace, hz,
    units_of_projection_closure hz a ha ho fun j => hmin _ _ ⟨.project .refl j⟩ (by omega)⟩
  | n + 4 =>
    have hu := units_of_projection_closure hz a ha ho fun j => hmin _ _ ⟨.project .refl j⟩ (by lia)
    let u (q : Fin 3) : Fin (n + 4) → Bool := Pi.single ⟨q.val, by omega⟩ true
    have hm := mem_of_cofactor_closure (by decide)
      (hmin _ (cofactor S ⟨3, by omega⟩ false) ⟨.cofactor .refl ⟨3, by omega⟩ false⟩ (by omega))
      u (fun q => hu _) (fun q => Pi.single_eq_of_ne (Fin.ne_of_val_ne (Nat.ne_of_gt q.isLt)) _)
    have h0 : (fun p => Cslib.majority 3 (fun q => u q p)) = 0 := funext fun p =>
      (by decide : ∀ f : Fin 3 → Bool, (∀ x y, f x = true → f y = true → x = y) →
        Cslib.majority 3 f = false) _ fun x y hx hy => by
        simp only [u, Pi.single_apply, Bool.zero_eq_false] at hx hy
        grind [Fin.ext_iff]
    exact absurd (h0 ▸ hm) hz

private theorem parity_eq_true_of_units {R : Set (Fin n → Bool)}
    (hp : IsPolymorphism (Cslib.parity 3) R) (hz : (0 : Fin n → Bool) ∉ R)
    (hu : ∀ i, Pi.single i true ∈ R) {x : Fin n → Bool} (hx : x ∈ R) :
    Cslib.parityOn Finset.univ x = true := by
  obtain ⟨⟨vs, b⟩, he, he0⟩ := exists_separating_affineEquation hp hz
  have hb : b = true :=
    Bool.eq_true_of_not_eq_false fun h => he0 (h ▸ List.sum_eq_zero fun _ hm => by simp_all)
  obtain ⟨s, hs⟩ := (BitString.exists_eq_parityOn_iff (f := fun a : Fin n → Bool =>
    (vs.map a).sum)).mpr fun a c => by rw [Pi.add_def, List.sum_map_add, Bool.add_eq_xor]
  have hsall : s = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => by
    simpa [AffineEquation.Holds, congrFun hs, hb, parityOn_single] using he _ (hu i)
  simpa [AffineEquation.Holds, congrFun hs, hsall, hb] using he x hx

private theorem proper_even_impossible {R : Set (Fin (n + 1) → Bool)}
    (hz : (0 : Fin (n + 1) → Bool) ∉ R) (hu : ∀ i, Pi.single i true ∈ R)
    (hc : ∀ j, IsPolymorphism (Cslib.parity 3) (cofactor R j false))
    {v : Fin (n + 1) → Bool} (hv : v ∈ R)
    (heven : Cslib.parityOn Finset.univ v = false) : v = fun _ => true := by
  ext j
  by_contra hh
  have hj : v j = false := Bool.eq_false_iff.mpr hh
  have h0 : j.insertNth (α := fun _ => Bool) false 0 = 0 := Fin.insertNth_eq_iff.2 ⟨rfl, rfl⟩
  have hodd := parity_eq_true_of_units (hc j) (fun h => hz (h0 ▸ h))
    (fun i => show j.insertNth false (Pi.single i true) ∈ R from
      (Fin.insertNth_eq_iff.mpr ⟨by simp [(Fin.succAbove_ne j i).symm, Bool.zero_eq_false],
        funext fun k => by simp [Fin.removeNth, Pi.single_apply, Fin.succAbove_inj]⟩ :
        j.insertNth false (Pi.single i true) =
          (Pi.single (j.succAbove i) true : Fin (n + 1) → Bool)) ▸ hu _)
    (hj ▸ remove_mem_cofactor hv j)
  simp_all [Cslib.parityOn_eq_sum, Fin.sum_univ_succAbove _ j, Fin.removeNth, ← Bool.zero_eq_false]

/-- Every parity-failing Boolean relation has a binary parity-failing ordered minor. This
arbitrary-arity reconstruction uses actual projection/cofactor/twist traces. Affine separation
is used only to prove the even-tuple cancellation step, not as a gadget or minor oracle. -/
theorem exists_binary_parity_minor {R : Set (Fin m → Bool)}
    (h : ¬IsPolymorphism (Cslib.parity 3) R) :
    ∃ S : Set (Fin 2 → Bool), Nonempty (Trace R S) ∧ ¬IsPolymorphism (Cslib.parity 3) S ∧
      (0 : Fin 2 → Bool) ∉ S ∧ (∀ i, Pi.single i true ∈ S) := by
  obtain ⟨n, S, trace, hz, hb, ⟨a, ha, ho⟩, hmin⟩ :=
    exists_normalized_minimal_failure (by decide) h
  match n with
  | 0 | 1 => exact absurd (parity_preserves_of_arity_le_one (by omega)) hb
  | 2 => exact ⟨S, trace, hb, hz,
    units_of_projection_closure hz a ha ho fun j => hmin _ _ ⟨.project .refl j⟩ (by omega)⟩
  | n + 3 =>
    exfalso
    have hc (j : Fin (n + 3)) (b : Bool) : IsPolymorphism (Cslib.parity 3) (cofactor S j b) :=
      hmin _ _ ⟨.cofactor .refl j b⟩ (by omega)
    have hu := units_of_projection_closure hz a ha ho fun j => hmin _ _ ⟨.project .refl j⟩ (by lia)
    obtain ⟨q, hq⟩ : ∃ k : Fin 3, Cslib.parityOn Finset.univ (a k) = false := by
      by_contra hh
      have he := congrArg (fun g : Fin (n + 3) → Bool => ∑ i, g i) ho
      simp only [Cslib.parity, Cslib.parityOn_eq_sum, Fin.sum_univ_three,
        Finset.sum_add_distrib, Pi.zero_apply, Finset.sum_const_zero] at he
      simp_all [Cslib.parityOn_eq_sum, BooleanRing.add_self]
    have hqfull := proper_even_impossible hz hu (hc · false) (ha q) hq
    have hmod : (n + 3) % 2 ≠ 1 := by simpa [Cslib.parityOn, hqfull] using hq
    have hsum (j : Fin (n + 3)) (b : Bool) {x y z : Fin (n + 3) → Bool}
        (hx : x ∈ S) (hy : y ∈ S) (hz' : z ∈ S)
        (hxj : x j = b) (hyj : y j = b) (hzj : z j = b) : x + y + z ∈ S :=
      (Fin.insertNth_eq_iff.mpr ⟨by simp [hxj, hyj, hzj, BooleanRing.add_self], rfl⟩ :
        j.insertNth b (j.removeNth (x + y + z)) = x + y + z) ▸
        isPolymorphism_parity_iff.mp (hc j b) _ (hxj ▸ remove_mem_cofactor hx j)
          _ (hyj ▸ remove_mem_cofactor hy j) _ (hzj ▸ remove_mem_cofactor hz' j)
    let f (r : Fin 4) : Fin (n + 3) := ⟨r.val, by lia⟩
    let w : Fin (n + 3) → Bool := Pi.single (f 0) true + Pi.single (f 1) true + Pi.single (f 2) true
    have hw : w ∈ S := hsum (f 3) false (hu (f 0)) (hu (f 1)) (hu (f 2))
      (by simp [f, Bool.zero_eq_false]) (by simp [f, Bool.zero_eq_false])
      (by simp [f, Bool.zero_eq_false])
    have hv := hsum (f 0) true (hqfull ▸ ha q) (hu (f 0)) hw rfl (Pi.single_eq_same _ _)
      (by simp [w, f])
    have hj := congrFun (proper_even_impossible hz hu (hc · false) hv
      (by simp [w, Cslib.parityOn_add, hqfull ▸ hq, parityOn_single])) (f 1)
    simp [w, f] at hj

/-- A normalized binary parity failure has exactly the three nonzero tuples. In particular
the minimum-failure argument has not produced an empty or two-tuple relation. -/
theorem binary_parity_failure_eq {S : Set (Fin 2 → Bool)}
    (h : ¬IsPolymorphism (Cslib.parity 3) S) (hz : (0 : Fin 2 → Bool) ∉ S) :
    S = {x | x ≠ 0} := by
  ext x
  refine ⟨fun hx h0 => hz (h0 ▸ hx), fun hx => by_contra fun hxs => h fun a ha => ?_⟩
  obtain ⟨j, hj⟩ := (by decide : ∀ (x : Fin 2 → Bool) (a : Fin 3 → Fin 2 → Bool), x ≠ 0 →
    (∀ j, a j ≠ 0 ∧ a j ≠ x) → ∃ j, (fun i => Cslib.parity 3 (fun k => a k i)) = a j)
    x a hx fun j => ⟨fun h0 => hz (h0 ▸ ha j), fun he => hxs (he ▸ ha j)⟩
  exact hj ▸ ha j

/-- Every relation failing ternary parity has an actual finite ordered trace to NAND.
Only projections, cofactors and single-port twists occur in the returned trace. -/
theorem exists_nand_trace {R : Set (Fin m → Bool)}
    (h : ¬IsPolymorphism (Cslib.parity 3) R) : Nonempty (Trace R nand) := by
  obtain ⟨S, ⟨trace⟩, hb, hz, _⟩ := exists_binary_parity_minor h
  have ht : twist S (fun _ => true) = nand := binary_parity_failure_eq hb hz ▸ Set.ext (by decide)
  exact ⟨ht ▸ trace.translate (fun _ => true)⟩

end Cslib.Logic.PL.CSP.RelationMinor
