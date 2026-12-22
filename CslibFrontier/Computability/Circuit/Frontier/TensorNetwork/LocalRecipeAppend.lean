/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRoutes
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedClaimAppend
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.GetD

/-!
# Composing local recipes along appended prepared contractions

`PreparedContraction.append` composes a lower stage `a` with an upper stage `b`: the composite
hidden choice is the upper choice together with one lower choice per middle position, and the
lower stage at a middle position runs on the old assignment that the upper stage hands to it.

`LocalRecipe.compose` performs the same composition on recipes by substitution. The composite
hidden word is the upper hidden word followed by the lower hidden words, in the owner order of
the upper recipe. A lower hidden bit moves to its offset, and a lower received bit `j` becomes
bit `j` of the upper old output feeding that lower stage. A route lists the composite fields
(each an upper field or a lower field) and the composite old outputs (each a lower old output).

## Main results

* `Recipe.Represents.append` assembles the hidden word, checks the label counts and
  verifies the routed fields and old outputs.
* `Recipe.Represents.appendOfOrders` constructs the route and composite orders from the
  stage representations and an arbitrary scalar bank of the composite.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking
namespace Recipe

section Words

open SixPartyLayout

/-- Concatenate a word with an ordered family of words. -/
private def joinWords (h : ℕ) {n : ℕ} (w : Fin n → ℕ) {total : ℕ} (eq : h + ∑ i, w i = total) :
    BitString h × ((i : Fin n) → BitString (w i)) ≃ BitString total :=
  ((Equiv.refl _).prodCongr (sliceFields w).symm).trans
    ((Fin.appendEquiv h _).trans (Equiv.arrowCongr (finCongr eq) (Equiv.refl Bool)))

variable {h n total : ℕ} {w : Fin n → ℕ} (eq : h + ∑ i, w i = total) (x : BitString h)
  (y : (i : Fin n) → BitString (w i))

/-- The first word is the prefix of a joined word. -/
private theorem getD_joinWords_left (j : ℕ) (hj : j < h) :
    (List.ofFn (joinWords h w eq (x, y))).getD j false = (List.ofFn x).getD j false := by
  subst total
  rw [List.getD_ofFn_of_lt _ (show j < h + ∑ i, w i by omega), List.getD_ofFn_of_lt _ hj]
  exact Fin.append_left x ((sliceFields w).symm y) ⟨j, hj⟩

/-- Word `i` of the family starts after the first word and the earlier words of the family. -/
private theorem getD_joinWords_right (i : Fin n) (off : ℕ)
    (hoff : off = h + ∑ l : Fin i, w (Fin.castLE i.isLt.le l)) (j : ℕ) (hj : j < w i) :
    (List.ofFn (joinWords h w eq (x, y))).getD (off + j) false =
      (List.ofFn (y i)).getD j false := by
  subst total
  subst off
  let bits := (sliceFields w).symm y
  let p : Fin (∑ l, w l) := ⟨Packing.offset w id i + j,
    (Nat.add_lt_add_left hj _).trans_le (Packing.offset_add_le_sum w id i)⟩
  rw [← Packing.offset_id_eq_sum, Nat.add_assoc,
    List.getD_ofFn_of_lt _ (Nat.add_lt_add_left p.isLt _), List.getD_ofFn_of_lt _ hj]
  refine (Fin.append_right x bits p).trans ?_
  exact (sliceFields_apply w bits i ⟨j, hj⟩).symm.trans
    (congrFun (congrFun ((sliceFields w).apply_symm_apply y) i) _)

end Words

section Append

open PreparedContraction LocalRecipe

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}
  {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}
  {earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v}
  {decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)}
  {v : U} {Rb : LocalRecipe} {Ra : List LocalRecipe}
  {upperBank : b.ScalarBank v scalar}
  {lowerBank : ∀ mid : {z // last z = v}, a.ScalarBank mid.val scalar}
  {recOf : ((e : H) → BitString (T.width e)) → List Bool}
  {lowerB : {z // last z = v} → ((e : F) → BitString (M.width e)) → List Bool}
  {lowerA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
    ((e : E) → BitString (N.width e)) → List Bool}
  {orderB : B v ≃ Fin Rb.fields.length} {ownersB : {z // last z = v} ≃ Fin Rb.oldOut.length}
  {orderA : ∀ mid : {z // last z = v}, A mid.val ≃ Fin (lowerAt Ra (ownersB mid)).fields.length}
  {ownersA : ∀ mid : {z // last z = v},
    {u : V // first u = mid.val} ≃ Fin (lowerAt Ra (ownersB mid)).oldOut.length}
  (rb : Represents Rb b v upperBank recOf lowerB orderB ownersB)
  (ra : ∀ mid, Represents (lowerAt Ra (ownersB mid)) a mid.val (lowerBank mid) (lowerB mid)
    (lowerA mid) (orderA mid) (ownersA mid))

/-- The composite hidden word: the upper word followed by the lower words in owner order. -/
private def Represents.appendWord :
    (a.append b earlierKey decode).Hidden v ≃ BitString (lowerOffset Rb Ra Rb.oldOut.length) :=
  (rb.word.prodCongr ((Equiv.piCongrRight fun mid => (ra mid).word).trans
    (Equiv.piCongrLeft (fun i : Fin Rb.oldOut.length => BitString (lowerAt Ra i).hidden)
      ownersB))).trans
      (joinWords Rb.hidden (fun i => (lowerAt Ra i).hidden)
        (lowerOffset_eq_sum Rb Ra Rb.oldOut.length).symm)

/-- An upper source reads in the composite environment what it reads at the upper stage. -/
private theorem Represents.read_upperSubst (z : (a.append b earlierKey decode).Hidden v)
    (bits : (e : H) → BitString (T.width e)) (s : Src) :
    (Rb.upperSubst s).read (List.ofFn (rb.appendWord ra z), recOf bits) =
      s.read (List.ofFn (rb.word z.1), recOf bits) := by
  refine Src.read_subst (fun i hi => ?_) (by simp) (fun _ => rfl) s
  rw [zero_add]
  exact getD_joinWords_left _ _ _ i hi

/-- A source of the lower stage at `mid` reads in the composite environment what it reads at
that lower stage, on the bits handed down by the upper stage. -/
private theorem Represents.read_lowerSubst (z : (a.append b earlierKey decode).Hidden v)
    (bits : (e : H) → BitString (T.width e)) (mid : {z // last z = v}) (i : ℕ)
    (hi : (ownersB mid : ℕ) = i) (s : Src) :
    (lowerSubst Rb Ra i s).read (List.ofFn (rb.appendWord ra z), recOf bits) =
      s.read (List.ofFn ((ra mid).word (z.2 mid)),
        lowerB mid (b.oldAssignment v z.1 bits mid)) := by
  subst hi
  refine Src.read_subst (fun j hj => ?_) (by simp) (fun j => ?_) s
  · have := getD_joinWords_right (lowerOffset_eq_sum Rb Ra Rb.oldOut.length).symm (rb.word z.1)
      (Equiv.piCongrLeft (fun i : Fin Rb.oldOut.length => BitString (lowerAt Ra i).hidden) ownersB
        (fun mid => (ra mid).word (z.2 mid))) (ownersB mid) _ (lowerOffset_eq_sum ..) j hj
    rw [Equiv.piCongrLeft_apply_apply] at this
    exact this
  · rw [rb.read_upperSubst ra, ← Src.getD_readAll, rb.old z.1 bits mid,
      List.getD_eq_getElem _ _ (ownersB mid).isLt]
    rfl

/-- Admission and label counts of the composite recipe at a composite hidden choice. -/
private theorem Represents.append_admit_count {route : Route}
    (z : (a.append b earlierKey decode).Hidden v) (bits : (e : H) → BitString (T.width e)) :
    ((Rb.compose Ra route).admit (List.ofFn (rb.appendWord ra z), recOf bits) = true ↔
      ∀ m, ((a.append b earlierKey decode).selectParameters v z bits m).isSome) ∧
    ((Rb.compose Ra route).admit (List.ofFn (rb.appendWord ra z), recOf bits) = true →
      ∀ j : Fin k,
        ((Rb.compose Ra route).labels (List.ofFn (rb.appendWord ra z), recOf bits)).count j.val =
          (a.append b earlierKey decode).claim v
            (ScalarBank.append earlierKey decode upperBank lowerBank) z bits j) := by
  let envOf (mid : {z // last z = v}) : Env :=
    (List.ofFn ((ra mid).word (z.2 mid)), lowerB mid (b.oldAssignment v z.1 bits mid))
  let envs (i : ℕ) : Env :=
    if hi : i < Rb.oldOut.length then envOf (ownersB.symm ⟨i, hi⟩) else ([], [])
  have henvs (mid : {z // last z = v}) : envs (ownersB mid) = envOf mid := by
    simp [envs]
  have lower : ∀ i < Rb.oldOut.length, ∀ s, (lowerSubst Rb Ra i s).read
      (List.ofFn (rb.appendWord ra z), recOf bits) = s.read (envs i) := by
    intro i hi s
    simp only [envs, hi, ↓reduceDIte]
    exact rb.read_lowerSubst ra z bits _ i (by simp) s
  have hadmit := compose_admit_iff (route := route) (rb.read_upperSubst ra z bits) lower
  refine ⟨?_, fun admit j => ?_⟩
  · rw [hadmit, rb.admit z.1 bits]
    constructor
    · rintro ⟨hb, ha⟩ (m | ⟨mid, m⟩)
      · exact hb m
      · have := ha _ (ownersB mid).isLt
        rw [henvs] at this
        exact ((ra mid).admit _ _).1 this m
    · intro h
      refine ⟨fun m => h (.inl m), fun i hi => ?_⟩
      obtain ⟨mid, hmid⟩ := ownersB.surjective ⟨i, hi⟩
      obtain rfl : (ownersB mid : ℕ) = i := by rw [hmid]
      rw [henvs]
      exact ((ra mid).admit _ _).2 fun m => h (.inr ⟨mid, m⟩)
  · obtain ⟨hb, ha⟩ := hadmit.1 admit
    rw [count_compose_labels (route := route) (rb.read_upperSubst ra z bits) lower, claim_append,
      rb.count z.1 bits hb j, List.sum_map_range]
    congr 1
    let : Fintype {z // last z = v} := Fintype.ofFinite _
    rw [← ownersB.sum_comp]
    refine Finset.sum_congr rfl fun mid _ => ?_
    have hadm := ha _ (ownersB mid).isLt
    rw [henvs] at hadm ⊢
    exact (ra mid).count _ _ hadm j

/-- Each composite field reads the prepared word of its key: the upper field for a key
introduced by the upper stage, and the routed lower field for a key recovered from a middle
position. -/
private theorem Represents.append_field {route : Route}
    {orderC : B v ≃ Fin (Rb.compose Ra route).fields.length}
    (fresh : ∀ key, decode v key = none →
      route.fields[(orderC key : ℕ)]? = some (.inl (orderB key)))
    (inherited : ∀ key mid lk, decode v key = some ⟨mid, lk⟩ →
      route.fields[(orderC key : ℕ)]? = some (.inr ((ownersB mid : ℕ), (orderA mid lk : ℕ))))
    (z : (a.append b earlierKey decode).Hidden v) (bits : (e : H) → BitString (T.width e))
    (key : B v) :
    List.ofFn ((a.append b earlierKey decode).sourceWord v z bits key).2 =
      Src.readAll (List.ofFn (rb.appendWord ra z), recOf bits)
        (Rb.compose Ra route).fields[orderC key] := by
  have hget (r : ℕ ⊕ ℕ × ℕ) (hr : route.fields[(orderC key : ℕ)]? = some r) :
      (Rb.compose Ra route).fields[orderC key] = routeField Rb Ra r :=
    Option.some.inj ((List.getElem?_eq_getElem (orderC key).isLt).symm.trans (by
      change (route.fields.map (routeField Rb Ra))[(orderC key : ℕ)]? = _
      rw [List.getElem?_map, hr]; rfl))
  cases hd : decode v key with
  | none =>
    rw [hget _ (fresh key hd), show (a.append b earlierKey decode).sourceWord v z bits key =
      b.sourceWord v z.1 bits key by simp only [sourceWord, PreparedContraction.append, hd],
      rb.field z.1 bits key, routeField, Src.readAll_map (rb.read_upperSubst ra z bits),
      List.getD_eq_getElem _ _ (orderB key).isLt]; rfl
  | some p =>
    obtain ⟨mid, lk⟩ := p
    rw [hget _ (inherited key mid lk hd),
      show (a.append b earlierKey decode).sourceWord v z bits key =
        a.sourceWord mid.val (z.2 mid) (b.oldAssignment v z.1 bits mid) lk by
        simp only [sourceWord, PreparedContraction.append, hd],
      (ra mid).field _ _ lk, routeField, Src.readAll_map (rb.read_lowerSubst ra z bits mid _ rfl),
      List.getD_eq_getElem _ _ (orderA mid lk).isLt]; rfl

/-- Each composite owner reads its received bits, on its old assignment, from its routed lower
old output. -/
private theorem Represents.append_old {route : Route}
    {ownersC : {u : V // (last ∘ first) u = v} ≃ Fin (Rb.compose Ra route).oldOut.length}
    (owners : ∀ u, route.old[(ownersC u : ℕ)]? =
      some ((ownersB (composeFiber first last v u).1 : ℕ),
        (ownersA _ (composeFiber first last v u).2 : ℕ)))
    (z : (a.append b earlierKey decode).Hidden v) (bits : (e : H) → BitString (T.width e))
    (u : {u : V // (last ∘ first) u = v}) :
    lowerA (composeFiber first last v u).1 (composeFiber first last v u).2
        ((a.append b earlierKey decode).oldAssignment v z bits u) =
      Src.readAll (List.ofFn (rb.appendWord ra z), recOf bits)
        (Rb.compose Ra route).oldOut[ownersC u] := by
  let x := composeFiber first last v u
  have hget : (Rb.compose Ra route).oldOut[ownersC u] =
      routeOld Rb Ra ((ownersB x.1 : ℕ), (ownersA _ x.2 : ℕ)) :=
    Option.some.inj ((List.getElem?_eq_getElem (ownersC u).isLt).symm.trans (by
      change (route.old.map (routeOld Rb Ra))[(ownersC u : ℕ)]? = _
      rw [List.getElem?_map, owners u]; rfl))
  rw [hget, routeOld, Src.readAll_map (rb.read_lowerSubst ra z bits x.1 _ rfl),
    List.getD_eq_getElem _ _ (ownersA _ x.2).isLt]
  exact (ra x.1).old (z.2 x.1) (b.oldAssignment v z.1 bits x.1) x.2

/-- **Recipes compose along appended contractions.** If `Rb` represents the upper stage `b` at
`v` and, for every middle position `mid`, the lower recipe at its owner number represents the
lower stage `a` at `mid` (receiving the bits that `Rb` hands to `mid`), then the composite recipe
represents `a.append b earlierKey decode` at `v`.

The route must list, at the composite number of each key, the upper field of a key that the
upper stage introduces and the lower field of a key recovered from a middle position. At the
composite number of each original owner, it must list that owner’s old output. -/
def Represents.append {route : Route}
    {orderC : B v ≃ Fin (Rb.compose Ra route).fields.length}
    {ownersC : {u : V // (last ∘ first) u = v} ≃ Fin (Rb.compose Ra route).oldOut.length}
    (fresh : ∀ key, decode v key = none →
      route.fields[(orderC key : ℕ)]? = some (.inl (orderB key)))
    (inherited : ∀ key mid lk, decode v key = some ⟨mid, lk⟩ →
      route.fields[(orderC key : ℕ)]? = some (.inr ((ownersB mid : ℕ), (orderA mid lk : ℕ))))
    (owners : ∀ u, route.old[(ownersC u : ℕ)]? =
      some ((ownersB (composeFiber first last v u).1 : ℕ),
        (ownersA _ (composeFiber first last v u).2 : ℕ))) :
    Represents (Rb.compose Ra route) (a.append b earlierKey decode) v
      (ScalarBank.append earlierKey decode upperBank lowerBank) recOf
      (fun u => lowerA (composeFiber first last v u).1 (composeFiber first last v u).2)
      orderC ownersC where
  word := rb.appendWord ra
  field := rb.append_field ra fresh inherited
  «admit» z bits := (rb.append_admit_count ra z bits).1
  count z bits := (rb.append_admit_count ra z bits).2
  old := rb.append_old ra owners

/-- Compose using the upper address order and the lexicographic order of the two ownership
fibers. The decoder determines which fields must be read from a lower stage. -/
def Represents.appendOfOrders
    (bank : (a.append b earlierKey decode).ScalarBank v scalar)
    (upper : Represents Rb b v bank.upper recOf lowerB orderB ownersB)
    (lower : ∀ mid, Represents (lowerAt Ra (ownersB mid)) a mid.val (bank.lower mid)
      (lowerB mid) (lowerA mid) (orderA mid) (ownersA mid)) :
    let counts := fun i : Fin Rb.oldOut.length => (lowerAt Ra i).oldOut.length
    let route := Route.ofOrders (decode v) orderB (fun mid => ownersB mid)
      (fun mid lk => orderA mid lk) counts
    let orderC : B v ≃ Fin (Rb.compose Ra route).fields.length :=
      orderB.trans (finCongr (by simp [compose, route, Route.ofOrders]))
    let ownersC : {u : V // (last ∘ first) u = v} ≃ Fin (Rb.compose Ra route).oldOut.length :=
      (composeFiber first last v).trans ((Equiv.sigmaCongrRight ownersA).trans
        ((Equiv.sigmaCongrLeft (β := fun i => Fin (counts i)) ownersB).trans
          (finSigmaFinEquiv.trans (finCongr (by simp [compose, route, Route.ofOrders])))))
    Represents (Rb.compose Ra route) (a.append b earlierKey decode) v bank recOf
      (fun u => lowerA (composeFiber first last v u).1 (composeFiber first last v u).2)
      orderC ownersC :=
  let counts := fun i : Fin Rb.oldOut.length => (lowerAt Ra i).oldOut.length
  ScalarBank.append_upper_lower bank ▸ upper.append lower
    (fun key h => (Route.fields_ofOrders (decode v) orderB _ _ counts key).trans (by rw [h]; rfl))
    (fun key mid lk h =>
      (Route.fields_ofOrders (decode v) orderB _ _ counts key).trans (by rw [h]; rfl))
    (fun u =>
      let p := composeFiber first last v u
      Route.old_ofOrders (decode v) orderB _ _ counts (ownersB p.1) (ownersA p.1 p.2))

end Append

end Recipe

end Cslib.Circuits.Frontier.ShrinkPacking
