/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Solid
import CslibFrontier.Computability.Languages.LanguageHom

/-!
# Morphic images of solid codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 11.6, p. 591] state that a
non-erasing morphism `φ` maps every solid code to a solid code iff `φ` is injective on letters
and `{φ(a), φ(b)}` is a solid code for all letters `a, b`. The first part of the theorem, closure
under inverse non-erasing morphisms, is `Cslib.Language.IsSolid.preimage`; this module proves
the second part (`forall_isSolid_image_iff`). The non-erasing premise is dropped: each side of
the equivalence already forces `φ(a) ≠ ε` for every letter `a`.

The proof rests on the synchronization property of solid codes: an occurrence of a codeword in
a product of codewords is one of the factors (`IsSolid.exists_eq_take_of_flatten_eq`).

## Main results

* `Cslib.Language.isSolid_iff_forall_pair`: solidity is a property of pairs of words.
* `Cslib.Language.IsSolid.exists_eq_take_of_flatten_eq`: synchronization.
* `Cslib.Language.IsSolid.image`: the image of a solid code under a morphism that is injective
  on letters and maps the letters to a solid code is a solid code.
* `Cslib.Language.forall_isSolid_image_iff`: Theorem 11.6 (second part), for every morphism.
* `Cslib.Language.IsSolid.isInfixFree_image_iff`, `Cslib.Language.IsSolid.isSolid_image_iff`: a
  morphism that is injective on letters with a solid code of letter images preserves and reflects
  infix-freeness and solidity. The corresponding statements for unique decodability, prefix- and
  suffix-freeness need weaker hypotheses
  (`Cslib.Language.isUniquelyDecodable_image_languageHom_iff`,
  `Cslib.Language.isPrefixFree_image_languageHom_iff`,
  `Cslib.Language.isSuffixFree_image_languageHom_iff`).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory

variable {α β : Type*} {K C : Set (List α)}

/-- Solidity is a property of pairs: a language is a solid code iff each set of at most two of
its words is. -/
theorem isSolid_iff_forall_pair :
    IsSolid K ↔ ∀ u ∈ K, ∀ v ∈ K, IsSolid ({u, v} : Set (List α)) := by
  constructor
  · exact fun hK u hu v hv => hK.anti (Set.insert_subset hu (by simpa using hv))
  · intro h
    refine ⟨fun hε => (h [] hε [] hε).1 (Set.mem_insert _ _), fun x hx y hy => ?_,
      fun u₁ u₂ u₃ h₁ h₂ h₃ hx hy => ?_⟩
    · exact (h x hx y hy).2.1 x (Set.mem_insert _ _) y (by simp)
    · exact (h _ hx _ hy).2.2 u₁ u₂ u₃ h₁ h₂ h₃ (Set.mem_insert _ _) (by simp)

/-- **Synchronization in solid codes.** An occurrence of a codeword `c` in a product `L` of
codewords is one of the factors: it starts after the first `i` factors and `c = L[i]`. -/
theorem IsSolid.exists_eq_take_of_flatten_eq (hC : IsSolid C) {c : List α} (hc : c ∈ C)
    {L : List (List α)} {x y : List α} (hL : ∀ d ∈ L, d ∈ C) (h : L.flatten = x ++ c ++ y) :
    ∃ i, ∃ hi : i < L.length, x = (L.take i).flatten ∧ L[i] = c := by
  -- compare the decomposition of `L.flatten` into the factors of `L` with one through `c`
  have hnil : AvoidsInfixes C [] := fun v hv hinf => hC.1 (List.eq_nil_of_infix_nil hinf ▸ hv)
  obtain ⟨dx, hdx, rfl⟩ := ErrorDecomposition.exists_isValid hC.1 x
  obtain ⟨dy, hdy, rfl⟩ := ErrorDecomposition.exists_isValid hC.1 y
  have heq := hC.errorDecomposition_unique
    (d := ⟨[], L.map fun d => (d, [])⟩) ⟨hnil, by simpa using fun d hd => ⟨hL d hd, hnil⟩⟩
    (hdx.splice hc hdy)
    (by rw [ErrorDecomposition.word_splice, ← h]; simp [ErrorDecomposition.word, Function.comp_def])
  simp only [ErrorDecomposition.splice, ErrorDecomposition.mk.injEq] at heq
  obtain ⟨hhead, hpairs⟩ := heq
  have hlen : dx.pairs.length < L.length := by
    have := congrArg List.length hpairs
    simp only [List.length_map, List.length_append, List.length_cons] at this
    omega
  have htake : (L.take dx.pairs.length).map (fun d => (d, ([] : List α))) = dx.pairs := by
    rw [List.map_take, hpairs, List.take_left]
  refine ⟨dx.pairs.length, hlen, ?_, ?_⟩
  · rw [ErrorDecomposition.word, ← hhead, ← htake]
    simp [Function.comp_def, Nat.min_eq_left hlen.le]
  · have := congrArg (·[dx.pairs.length]?) hpairs
    simp only [List.getElem?_map, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero, List.getElem?_eq_getElem hlen, Option.map_some] at this
    exact (Prod.mk.inj (Option.some.inj this)).1

variable {f : _root_.Language.Hom α β}

/-- An occurrence of a letter image `f [a]` in `f v`, over a solid code of letter images, starts
at the image of a prefix `v.take i`. -/
private theorem IsSolid.exists_eq_take_of_apply_eq (hC : IsSolid (Set.range fun a => f [a]))
    {v : List α} {a : α} {x y : List β} (h : f v = x ++ f [a] ++ y) :
    ∃ i, x = f (v.take i) ∧ f (v.drop i) = f [a] ++ y := by
  have h' := h
  rw [_root_.Language.Hom.apply_eq_flatMap, List.flatMap_def] at h'
  obtain ⟨i, -, hx, -⟩ := hC.exists_eq_take_of_flatten_eq ⟨a, rfl⟩
    (fun _ hc => by obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc; exact ⟨b, rfl⟩) h'
  rw [← List.map_take, ← List.flatMap_def, ← _root_.Language.Hom.apply_eq_flatMap] at hx
  refine ⟨i, hx, List.append_cancel_left (as := x) ?_⟩
  rw [hx, ← _root_.Language.Hom.map_append, List.take_append_drop, h, ← hx, List.append_assoc]

/-- Prefix reflection for a morphism that is injective on letters with a solid code of letter
images. -/
private theorem IsSolid.prefix_of_apply_prefix (hinj : Function.Injective fun a => f [a])
    (hC : IsSolid (Set.range fun a => f [a])) {x y : List α} (h : f x <+: f y) : x <+: y :=
  prefix_of_languageHom_prefix hinj (fun _ hu _ hv h => hC.2.1 _ hu _ hv h.isInfix) hC.1 h

/-- Infix reflection for a morphism that is injective on letters with a solid code of letter
images. -/
private theorem IsSolid.infix_of_apply_infix (hinj : Function.Injective fun a => f [a])
    (hC : IsSolid (Set.range fun a => f [a])) {u v : List α} (h : f u <:+: f v) : u <:+: v := by
  obtain ⟨x, y, hxy⟩ := h
  rcases u with _ | ⟨a, u'⟩
  · exact List.nil_infix
  obtain ⟨i, -, hdrop⟩ := hC.exists_eq_take_of_apply_eq (v := v) (a := a) (x := x)
    (y := f u' ++ y) (by rw [← hxy, _root_.Language.Hom.map_cons]; simp)
  obtain ⟨w, hw⟩ := hC.prefix_of_apply_prefix hinj
    (⟨y, by rw [hdrop, _root_.Language.Hom.map_cons, List.append_assoc]⟩ : f (a :: u') <+: _)
  exact ⟨v.take i, w, by rw [List.append_assoc, hw, List.take_append_drop]⟩

/-- The overlap part of `IsSolid.image`, when the first codeword of the second word fits in the
overlap. -/
private theorem IsSolid.not_overlap_apply_of_le (hK : IsSolid K)
    (hinj : Function.Injective fun a => f [a]) (hC : IsSolid (Set.range fun a => f [a]))
    {u : List α} {b : α} {v' : List α} (hu : u ∈ K) (hv : b :: v' ∈ K) {p s t : List β}
    (hp : p ≠ []) (hs : s ≠ []) (ht : t ≠ []) (hpu : f u = p ++ s) (hsv : f (b :: v') = s ++ t)
    (hle : (f [b]).length ≤ s.length) : False := by
  have hsv' : s ++ t = f [b] ++ f v' := by rw [← hsv, _root_.Language.Hom.map_cons]
  obtain ⟨r, hr⟩ := List.prefix_of_prefix_length_le
    (List.prefix_append (f [b]) (f v')) (⟨t, hsv'⟩ : s <+: _) hle
  obtain ⟨i, hx, hsdrop⟩ := hC.exists_eq_take_of_apply_eq (v := u) (a := b) (x := p) (y := r)
    (by rw [hpu, ← hr, List.append_assoc])
  rw [hr] at hsdrop
  obtain ⟨w, hw⟩ := hC.prefix_of_apply_prefix hinj (x := u.drop i) (y := b :: v')
    ⟨t, by rw [hsdrop, hsv]⟩
  have hw0 : w ≠ [] := by
    rintro rfl
    rw [List.append_nil] at hw
    rw [← hw, hsdrop] at hsv
    exact ht (by simpa using hsv)
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hp (by simpa using hx)
  have hd0 : u.drop i ≠ [] := fun h => hs (by rw [← hsdrop, h, _root_.Language.Hom.map_nil])
  have ht0 : u.take i ≠ [] := by
    rw [Ne, List.take_eq_nil_iff]
    rintro (h | h)
    · exact hi0 h
    · exact hK.1 (h ▸ hu)
  exact hK.2.2 (u.take i) (u.drop i) w ht0 hd0 hw0 (by rwa [List.take_append_drop]) (hw ▸ hv)

/-- The overlap part of `IsSolid.image`, when the overlap is shorter than the first codeword of
the second word. -/
private theorem IsSolid.not_overlap_apply_of_lt (hC : IsSolid (Set.range fun a => f [a]))
    {u : List α} {b : α} {v' : List α} (hu : u ≠ []) {p s t : List β} (hs : s ≠ [])
    (hpu : f u = p ++ s) (hsv : f (b :: v') = s ++ t) (hlt : s.length < (f [b]).length) :
    False := by
  have hsv' : s ++ t = f [b] ++ f v' := by rw [← hsv, _root_.Language.Hom.map_cons]
  obtain ⟨r, hr⟩ := List.prefix_of_prefix_length_le (⟨t, hsv'⟩ : s <+: _)
    (List.prefix_append (f [b]) _) hlt.le
  have hr0 : r ≠ [] := by
    rintro rfl
    rw [List.append_nil] at hr
    rw [hr] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨u', e, rfl⟩ := List.eq_nil_or_concat u |>.resolve_left hu
  have hge : f [e] <:+ p ++ s := by
    rw [← hpu, List.concat_eq_append, _root_.Language.Hom.map_append]
    exact List.suffix_append _ _
  rcases le_or_gt (f [e]).length s.length with hle' | hlt'
  · -- `f [e]` is a suffix of `s`, hence a proper infix of `f [b]`
    obtain ⟨q, hq⟩ := List.suffix_of_suffix_length_le hge (List.suffix_append p s) hle'
    have := congrArg List.length
      (hC.2.1 _ ⟨e, rfl⟩ _ ⟨b, rfl⟩ ⟨q, r, by rw [hq, hr]⟩ : f [e] = f [b])
    rw [← hr] at this
    simp only [List.length_append] at this
    have := List.length_pos_of_ne_nil hr0
    omega
  · -- `s` is a proper suffix of `f [e]` and a proper prefix of `f [b]`
    obtain ⟨q, hq⟩ := List.suffix_of_suffix_length_le (List.suffix_append p s) hge hlt'.le
    have hq0 : q ≠ [] := by
      rintro rfl
      rw [List.nil_append] at hq
      rw [hq] at hlt'
      exact lt_irrefl _ hlt'
    exact hC.2.2 q s r hq0 hs hr0 ⟨e, hq.symm⟩ ⟨b, hr.symm⟩

/-- The image of a solid code under a morphism that is injective on letters and maps the letters
to a solid code is a solid code. -/
theorem IsSolid.image (hK : IsSolid K) (hinj : Function.Injective fun a => f [a])
    (hC : IsSolid (Set.range fun a => f [a])) : IsSolid (f '' K) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨w, hw, h⟩
    obtain ⟨a, w', rfl⟩ := List.exists_cons_of_ne_nil fun h => hK.1 (h ▸ hw)
    rw [_root_.Language.Hom.map_cons, List.append_eq_nil_iff] at h
    exact hC.1 ⟨a, h.1⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    rw [hK.2.1 _ hu _ hv (hC.infix_of_apply_infix hinj h)]
  · intro p s t hp hs ht ⟨u, hu, hpu⟩ ⟨v, hv, hsv⟩
    obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil fun h => hK.1 (h ▸ hv)
    rcases le_or_gt (f [b]).length s.length with hle | hlt
    · exact hK.not_overlap_apply_of_le hinj hC hu hv hp hs ht hpu hsv hle
    · exact hC.not_overlap_apply_of_lt (fun h => hK.1 (h ▸ hu)) hs hpu hsv hlt

/-! ### Code properties of images under a solid code of letter images -/

/-- A morphism that is injective on letters with a solid code of letter images preserves and
reflects infix-freeness. -/
theorem IsSolid.isInfixFree_image_iff (hinj : Function.Injective fun a => f [a])
    (hC : IsSolid (Set.range fun a => f [a])) : IsInfixFree (f '' K) ↔ IsInfixFree K := by
  have hf : Function.Injective f := injective_languageHom_iff.mpr ⟨hinj, hC.isUniquelyDecodable⟩
  constructor
  · refine fun h x hx y hy ⟨s, t, hst⟩ => hf (h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨f s, f t, ?_⟩)
    rw [← _root_.Language.Hom.map_append, ← _root_.Language.Hom.map_append, hst]
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact congrArg f (h x hx y hy (hC.infix_of_apply_infix hinj hxy))

/-- A morphism that is injective on letters with a solid code of letter images preserves and
reflects solidity. -/
theorem IsSolid.isSolid_image_iff (hinj : Function.Injective fun a => f [a])
    (hC : IsSolid (Set.range fun a => f [a])) : IsSolid (f '' K) ↔ IsSolid K := by
  have hf : Function.Injective f := injective_languageHom_iff.mpr ⟨hinj, hC.isUniquelyDecodable⟩
  refine ⟨fun h => ?_, fun hK => hK.image hinj hC⟩
  have := h.preimage f fun w hw => by
    rw [_root_.Language.Hom.apply_eq_nil_iff] at hw
    exact List.eq_nil_iff_forall_not_mem.mpr fun a ha => hC.1 ⟨a, hw a ha⟩
  rwa [show {w | f w ∈ f '' K} = K from Set.preimage_image_eq K hf] at this

/-- Two one-letter words form a solid code. -/
private theorem isSolid_pair_singleton (a b : α) : IsSolid ({[a], [b]} : Set (List α)) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx1 : x.length = 1 := by rcases hx with rfl | rfl <;> rfl
    have hy1 : y.length = 1 := by rcases hy with rfl | rfl <;> rfl
    exact hxy.eq_of_length (hx1.trans hy1.symm)
  · intro u₁ u₂ u₃ h₁ h₂ _ hx _
    have : (u₁ ++ u₂).length = 1 := by rcases hx with h | h <;> rw [h] <;> rfl
    have := List.length_pos_of_ne_nil h₁
    have := List.length_pos_of_ne_nil h₂
    simp only [List.length_append] at *
    omega

/-- A two-letter word with distinct letters forms a solid code. -/
private theorem isSolid_singleton_pair {a b : α} (hab : a ≠ b) :
    IsSolid ({[a, b]} : Set (List α)) := by
  refine ⟨by simp, fun x hx y hy _ => hx.trans hy.symm, ?_⟩
  intro u₁ u₂ u₃ h₁ h₂ h₃ hx hy
  simp only [Set.mem_singleton_iff] at hx hy
  rcases u₁ with _ | ⟨x, _ | ⟨x', u₁⟩⟩
  · exact h₁ rfl
  · rcases u₂ with _ | ⟨y, _ | ⟨y', u₂⟩⟩
    · exact h₂ rfl
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hx hy
      exact hab (hy.1.symm.trans hx.2.1)
    · simp at hx
  · rcases u₂ with _ | ⟨y, u₂⟩
    · exact h₂ rfl
    · simp at hx

variable (f) in
/-- **Jürgensen–Konstantinidis, Theorem 11.6 (second part).** A morphism maps every solid code
to a solid code iff it is injective on letters and the images of any two letters form a solid
code. The source assumes the morphism non-erasing; both sides already imply this. -/
theorem forall_isSolid_image_iff :
    (∀ K : Set (List α), IsSolid K → IsSolid (f '' K)) ↔
      Function.Injective (fun a => f [a]) ∧ ∀ a b, IsSolid ({f [a], f [b]} : Set (List β)) := by
  constructor
  · intro h
    have hpair : ∀ a b, IsSolid ({f [a], f [b]} : Set (List β)) := fun a b => by
      have := h {[a], [b]} (isSolid_pair_singleton a b)
      rwa [Set.image_insert_eq, Set.image_singleton] at this
    refine ⟨fun a b hab => ?_, hpair⟩
    simp only at hab
    by_contra hne
    have hf : f [a] ≠ [] := fun h0 => (hpair a a).1 (by simp [h0])
    have hsol := h {[a, b]} (isSolid_singleton_pair hne)
    rw [Set.image_singleton] at hsol
    have hab' : f [a, b] = f [a] ++ f [a] := by
      rw [_root_.Language.Hom.map_cons, hab]
    exact hsol.2.2 (f [a]) (f [a]) (f [a]) hf hf hf hab'.symm hab'.symm
  · rintro ⟨hinj, hpair⟩ K hK
    refine hK.image hinj (isSolid_iff_forall_pair.mpr ?_)
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact hpair a b

end Cslib.Language
