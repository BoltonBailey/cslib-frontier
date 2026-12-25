/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.SyntacticMonoid
public import CslibFrontier.Computability.Languages.Code.ShuffleCodes

/-!
# Syntactic classes of codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §8, Theorem 8.2, p. 574] show that
for a language `L ⊆ X⁺` and an element `m` of its syntactic monoid with `1 ≠ m ≠ 0`, the
syntactic class `L' = σ_L⁻¹(m)` inherits some code properties of `L`. Here `σ_L` is
`L.homSyntacticMonoid ∘ ofList`, so `L'` is `(L.homSyntacticMonoid ∘ ofList) ⁻¹' {m}`, and
`m ≠ 0` reads "`m` is not a zero of the syntactic monoid" (`IsZeroElem`).

The source gives no proof. The one here: since `m` is not the zero, every word `u` of `L'` has a
context `a u b ∈ L` (`exists_append_append_mem_of_forall_ne_zero`), and then `a v b ∈ L` for every
`v ∈ L'`; the insertion relations of the classes involved are preserved by two-sided context
(`OShuffle.append_append`, `List.Sublist.append`), so a relation between two words of `L'`
transfers to two words of `L`.

## Main results

* `isAntichain_oShuffle_preimage_homSyntacticMonoid` (Theorem 8.2(1)): if `L` is an
  `oₙ`-code, so is `L'`.
* `isAntichain_oShuffle_preimage_homSyntacticMonoid_of_succ` (Theorem 8.2(2)): if `L` is a
  `pₙ₊₁`- or an `sₙ₊₁`-code, then `L'` is an `oₙ`-code.
* `isHypercode_preimage_homSyntacticMonoid` (Theorem 8.2(3)): if `L` is a hypercode, so is `L'`.
* `isZeroElem_homSyntacticMonoid_of_forall_not_mem`,
  `homSyntacticMonoid_eq_iff_forall_not_mem`: a nonempty residue of `L` is a syntactic class,
  the zero of the syntactic monoid (p. 568); with it,
  `preimage_homSyntacticMonoid_zero_counterexample` shows that `m ≠ 0` cannot be dropped.

The hypotheses `L ⊆ X⁺`, a finite alphabet and `|X| > 1` (p. 522) are not needed; `m ≠ 1` is used
only to keep the empty word out of `L'`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open FreeMonoid

variable {X : Type} {L : Language X}

/-- The class of a word `u` with no context `a u b` in `L` (a word of the residue `W_L`,
[JurgensenKonstantinidis1997, p. 567]) is the zero of the syntactic monoid (p. 568). -/
theorem isZeroElem_homSyntacticMonoid_of_forall_not_mem {u : List X}
    (hu : ∀ a b, a ++ u ++ b ∉ L) : IsZeroElem (L.homSyntacticMonoid (ofList u)) := by
  intro m
  obtain ⟨w, rfl⟩ := Con.mk'_surjective m
  rw [← ofList_toList w, ← map_mul, ← map_mul, ← ofList_append, ← ofList_append]
  refine ⟨_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mpr fun a b => ?_,
    _root_.Language.homSyntacticMonoid_iff_myhillCongruence.mpr fun a b => ?_⟩
  · exact iff_of_false (by simpa only [List.append_assoc] using hu a (w.toList ++ b)) (hu a b)
  · exact iff_of_false (by simpa only [List.append_assoc] using hu (a ++ w.toList) b) (hu a b)

/-- If the residue `W_L` [JurgensenKonstantinidis1997, p. 567] contains `u`, it is the syntactic
class of `u` (p. 568): a word lies in `W_L` iff its class is that of `u`. -/
theorem homSyntacticMonoid_eq_iff_forall_not_mem {u : List X} (hu : ∀ a b, a ++ u ++ b ∉ L)
    (w : List X) :
    L.homSyntacticMonoid (ofList w) = L.homSyntacticMonoid (ofList u) ↔
      ∀ a b, a ++ w ++ b ∉ L := by
  rw [_root_.Language.homSyntacticMonoid_iff_myhillCongruence]
  exact ⟨fun h a b hw => hu a b ((h a b).mp hw),
    fun hw a b => iff_of_false (hw a b) (hu a b)⟩

/-- A word whose syntactic class is not a zero has a context in `L`. -/
theorem exists_append_append_mem_of_forall_ne_zero {m : L.SyntacticMonoid}
    (hm : ∀ z, IsZeroElem z → m ≠ z) {u : List X} (hu : L.homSyntacticMonoid (ofList u) = m) :
    ∃ a b, a ++ u ++ b ∈ L := by
  by_contra! h
  exact hm _ (isZeroElem_homSyntacticMonoid_of_forall_not_mem h) hu.symm

/-- The class of the identity contains the empty word, so the other classes do not. -/
theorem nil_notMem_preimage_homSyntacticMonoid {m : L.SyntacticMonoid} (hm : m ≠ 1) :
    [] ∉ (L.homSyntacticMonoid ∘ ofList) ⁻¹' {m} :=
  fun h => hm ((Set.mem_singleton_iff.mp h).symm.trans (map_one _))

/-- If a relation `R` on words becomes `S` under two-sided context, and `S` relates no two
distinct words of `L`, then `R` relates no two distinct words of the syntactic class of a non-zero
element of the syntactic monoid. -/
private theorem eq_of_mem_preimage_of_append_append {R S : List X → List X → Prop}
    (hRS : ∀ {u v}, R u v → ∀ a b, S (a ++ u ++ b) (a ++ v ++ b))
    (hL : ∀ x ∈ L, ∀ y ∈ L, S x y → x = y) {m : L.SyntacticMonoid}
    (hm : ∀ z, IsZeroElem z → m ≠ z) :
    ∀ u ∈ (L.homSyntacticMonoid ∘ ofList) ⁻¹' {m}, ∀ v ∈ (L.homSyntacticMonoid ∘ ofList) ⁻¹' {m},
      R u v → u = v := by
  intro u hu v hv huv
  have hu : L.homSyntacticMonoid (ofList u) = m := hu
  have hv : L.homSyntacticMonoid (ofList v) = m := hv
  obtain ⟨a, b, hab⟩ := exists_append_append_mem_of_forall_ne_zero hm hu
  have hab' : a ++ v ++ b ∈ L :=
    (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp (hu.trans hv.symm) a b).mp hab
  exact List.append_cancel_left (List.append_cancel_right (hL _ hab _ hab' (hRS huv a b)))

/-- **[JurgensenKonstantinidis1997, Theorem 8.2(1)]**: if `L` is an `oₙ`-code and the element
`m` of its syntactic monoid is neither the identity nor a zero, then the syntactic class
`σ_L⁻¹(m)` is an `oₙ`-code of nonempty words. -/
theorem isAntichain_oShuffle_preimage_homSyntacticMonoid {n : ℕ}
    (hL : IsAntichain (OShuffle n) L) {m : L.SyntacticMonoid} (hm1 : m ≠ 1)
    (hm0 : ∀ z, IsZeroElem z → m ≠ z) :
    [] ∉ (L.homSyntacticMonoid ∘ ofList) ⁻¹' {m} ∧
      IsAntichain (OShuffle n) ((L.homSyntacticMonoid ∘ ofList) ⁻¹' {m}) :=
  ⟨nil_notMem_preimage_homSyntacticMonoid hm1,
    fun u hu v hv hne h => hne (eq_of_mem_preimage_of_append_append
      (fun h => h.append_append) (fun _ hx _ hy => hL.eq hx hy) hm0 u hu v hv h)⟩

/-- **[JurgensenKonstantinidis1997, Theorem 8.2(2)]**: if `L` is a `pₙ₊₁`- or an `sₙ₊₁`-code and
the element `m` of its syntactic monoid is neither the identity nor a zero, then the syntactic
class `σ_L⁻¹(m)` is an `oₙ`-code of nonempty words. -/
theorem isAntichain_oShuffle_preimage_homSyntacticMonoid_of_succ {n : ℕ}
    (hL : IsAntichain (PShuffle (n + 1)) L ∨ IsAntichain (SShuffle (n + 1)) L)
    {m : L.SyntacticMonoid} (hm1 : m ≠ 1) (hm0 : ∀ z, IsZeroElem z → m ≠ z) :
    [] ∉ (L.homSyntacticMonoid ∘ ofList) ⁻¹' {m} ∧
      IsAntichain (OShuffle n) ((L.homSyntacticMonoid ∘ ofList) ⁻¹' {m}) := by
  refine ⟨nil_notMem_preimage_homSyntacticMonoid hm1, fun u hu v hv hne h => hne ?_⟩
  rcases hL with hL | hL
  · exact eq_of_mem_preimage_of_append_append (fun h a b => (h.append_append a b).pShuffle_succ)
      (fun _ hx _ hy => hL.eq hx hy) hm0 u hu v hv h
  · exact eq_of_mem_preimage_of_append_append (fun h a b => (h.append_append a b).sShuffle_succ)
      (fun _ hx _ hy => hL.eq hx hy) hm0 u hu v hv h

/-- **[JurgensenKonstantinidis1997, Theorem 8.2(3)]**: if `L` is a hypercode and the element `m`
of its syntactic monoid is neither the identity nor a zero, then the syntactic class `σ_L⁻¹(m)`
is a hypercode of nonempty words. -/
theorem isHypercode_preimage_homSyntacticMonoid (hL : IsHypercode L) {m : L.SyntacticMonoid}
    (hm1 : m ≠ 1) (hm0 : ∀ z, IsZeroElem z → m ≠ z) :
    [] ∉ (L.homSyntacticMonoid ∘ ofList) ⁻¹' {m} ∧
      IsHypercode ((L.homSyntacticMonoid ∘ ofList) ⁻¹' {m}) :=
  ⟨nil_notMem_preimage_homSyntacticMonoid hm1, eq_of_mem_preimage_of_append_append
    (fun h a b => (h.append_left a).append_right b) hL hm0⟩

/-- The hypothesis `m ≠ 0` of Theorem 8.2 [JurgensenKonstantinidis1997, p. 574] cannot be
dropped: the code `{a}` (here `a = true`, `b = false`) is an outfix code and a hypercode, but its
zero class contains `b` and `ab`, so it is neither an `o₁`-code nor a hypercode. -/
theorem preimage_homSyntacticMonoid_zero_counterexample :
    let L : Language Bool := {[true]}
    let z := L.homSyntacticMonoid (ofList [false])
    IsAntichain (OShuffle 1) L ∧ IsHypercode L ∧ IsZeroElem z ∧ z ≠ 1 ∧
      ¬ IsAntichain (OShuffle 1) ((L.homSyntacticMonoid ∘ ofList) ⁻¹' {z}) ∧
      ¬ IsHypercode ((L.homSyntacticMonoid ∘ ofList) ⁻¹' {z}) := by
  intro L z
  have hres : ∀ u : List Bool, false ∈ u → ∀ a b, a ++ u ++ b ∉ L := fun u hu a b h => by
    have h' : a ++ u ++ b = [true] := h
    have : false ∈ a ++ u ++ b := by simp [hu]
    simp [h'] at this
  have hz : ∀ u : List Bool, false ∈ u →
      L.homSyntacticMonoid (ofList u) = L.homSyntacticMonoid (ofList [false]) := fun u hu =>
    (isZeroElem_homSyntacticMonoid_of_forall_not_mem (hres u hu)).eq
      (isZeroElem_homSyntacticMonoid_of_forall_not_mem (hres _ (by simp)))
  have hmem : [true, false] ∈ (L.homSyntacticMonoid ∘ ofList) ⁻¹' {z} := hz _ (by simp)
  have hsing : ∀ x ∈ L, ∀ y ∈ L, x = y := fun x hx y hy =>
    (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
  refine ⟨fun x hx y hy hne _ => hne (hsing x hx y hy), fun x hx y hy _ => hsing x hx y hy,
    isZeroElem_homSyntacticMonoid_of_forall_not_mem (hres _ (by simp)), fun h => ?_,
    fun h => h rfl hmem (by simp) ⟨[], [([true], [false])], rfl, rfl, rfl⟩,
    fun h => absurd (h _ rfl _ hmem (by simp)) (by simp)⟩
  have h' : L.homSyntacticMonoid (ofList [false]) = L.homSyntacticMonoid (ofList []) :=
    h.trans (map_one _).symm
  exact hres [false] (by simp) [] [true]
    ((_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp h' [] [true]).mpr rfl)

end Cslib.Language
