/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PackedNegations
public import CslibFrontier.Computability.Circuit.Clique
import Mathlib.Tactic.Ring

/-!
# Realizing independent copies of a test by a monotone projection of clique

A finite version of the control construction in [Sheshadri, Lemma 18][Sheshadri2026Sunflowers].
A local certificate chooses one symbol per part. Binary compatibility constraints check these
symbols, and a symbol can require any set of input bits to be present. Induced matchings
allow different copies to occupy the same two groups of vertices. A colouring of the positions
that is injective on each side of each matching lets the clique pay for colours instead of
positions, after [Nunley2026] (v1, Section 13).

## Main results

* `packs_clique` constructs the projection from a certificate and induced matchings.
-/

namespace Cslib.Circuits.Boolean.Signed
open Cslib.BitString.Graph Fintype
noncomputable section

variable {l m k b : ℕ}

private theorem clique_slots {V S : Type} [Fintype V] [Fintype S] [Nonempty V]
    (room : card V ≤ m) (total : card S = k)
    (test : (Fin b → BitString l) → V → V → Prop)
    (irr : ∀ X v, ¬ test X v v)
    (locality : ∀ v w, ∃ d : (Fin b × Fin l) ⊕ Bool, ∀ X : Fin b → BitString l,
      d.elim (fun p => X p.1 p.2) id = true ↔ test X v w ∧ test X w v)
    (g : BooleanFunction l)
    (ok : ∀ X, (∃ h : S → V, ∀ i j, i ≠ j → test X (h i) (h j)) ↔
      ∃ i, g (X i) = true) : Packs (clique m k) b g := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show card V ≤ card (Fin m) by simpa)
  let p := Function.invFun e
  have inv : Function.LeftInverse p e := Function.leftInverse_invFun e.injective
  choose d hd using locality
  let label (a b : Fin m) :=
    if a ≤ b then d (p a) (p b) else d (p b) (p a)
  have symm (a b : Fin m) : label a b = label b a := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [label, h.le, h.not_ge]
    · rfl
    · simp [label, h.le, h.not_ge]
  let ρ (i : Fin (edgeCount m)) := Sym2.lift ⟨label,symm⟩ ((edgeEquiv m).symm i).val
  refine ⟨ρ,fun X => ?_⟩
  let z := fun i => (ρ i).elim (fun j => X j.1 j.2) id
  have adj {i j : Fin m} (ne : i ≠ j) :
      (graph z).Adj i j ↔ test X (p i) (p j) ∧ test X (p j) (p i) := by
    rw [graph_adj ne]
    simp only [z, ρ, edge, Equiv.symm_apply_apply, Sym2.lift_mk, label]
    split
    · exact hd _ _ _
    · exact (hd _ _ _).trans and_comm
  rw [← ok X, clique_eq_true_iff]
  constructor
  · rintro ⟨s,hs⟩
    let a : S ≃ ↥s := Fintype.equivOfCardEq (by rw [total, Fintype.card_coe, hs.card_eq])
    refine ⟨fun i => p (a i), fun i j ne => ?_⟩
    have ij : (a i).val ≠ (a j).val := fun eq => ne (a.injective (Subtype.ext eq))
    exact ((adj ij).mp (hs.isClique (a i).property (a j).property ij)).1
  · rintro ⟨h,hh⟩
    have inj : Function.Injective h := by
      intro i j eq
      by_contra ne
      exact irr X _ (eq ▸ hh i j ne)
    let f : S ↪ Fin m := ⟨fun i => e (h i), e.injective.comp inj⟩
    refine ⟨Finset.univ.map f, ?_, by simp [total]⟩
    intro i hi j hj ne
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hj
    have uv : u ≠ v := fun eq => ne (congrArg f eq)
    apply (adj ne).mpr
    have pf (i : S) : p (f i) = h i := inv _
    simpa only [pf] using And.intro (hh u v uv) (hh v u uv.symm)


variable {a t u : ℕ} {D J P A : Type}

private abbrev Control (t : ℕ) (P A : Type) := Fin t ⊕ P × A
private abbrev Site (a t u : ℕ) (D J P A : Type) :=
  (Fin a × D × Bool) ⊕ (Fin a × D) ⊕ (J × Control t P A) ⊕ Fin u
private abbrev Slot (l t u : ℕ) (P : Type) := Fin l ⊕ Fin l ⊕ (Fin t ⊕ P) ⊕ Fin u

local notation "L" x => Sum.inl x
local notation "R" x => Sum.inr (Sum.inl x)
local notation "C" x => Sum.inr (Sum.inr (Sum.inl x))
local notation "U" x => Sum.inr (Sum.inr (Sum.inr x))

private def part : Control t P A → Fin t ⊕ P := Sum.map id Prod.fst

variable (left right : J → Fin l → D) {E : Type} (col : D → E)
    (pair : P → A → P → A → Prop) (need : P → A → Fin l → Prop)

private def compatible : Control t P A → Control t P A → Prop
  | .inr (p,x), .inr (q,y) => pair p x q y
  | _, _ => True

private def reads : Control t P A → Fin l → Bool → Prop
  | .inr (p,x), i, b => need p x i → b = true
  | .inl _, _, _ => True

private abbrev Blocks (a : ℕ) (J : Type) := Fin a × Fin a × J

private def link (X : Blocks a J → BitString l) :
    Site a t u D J P A → Site a t u D J P A → Prop
  | L x, L y => x.1 = y.1 ∧ col x.2.1 ≠ col y.2.1
  | R x, R y => x.1 = y.1 ∧ col x.2 ≠ col y.2
  | L x, R y => ∀ j i, (x.2.1,y.2) = (left j i, right j i) →
      x.2.2 = true → X (x.1,y.1,j) i = true
  | C x, C y => x.1 = y.1 ∧ part x.2 ≠ part y.2 ∧ compatible pair x.2 y.2
  | C x, L y => compatible pair x.2 x.2 ∧
      ∃ i, y.2.1 = left x.1 i ∧ reads need x.2 i y.2.2
  | C x, R y => ∃ i, y.2 = right x.1 i
  | U x, U y => x ≠ y
  | _, _ => True

private theorem fixed {p : Prop} {B : Type} :
    ∃ d : (B × Fin l) ⊕ Bool, ∀ X : B → BitString l,
      d.elim (fun i => X i.1 i.2) id = true ↔ p := by
  classical
  exact ⟨.inr (decide p), fun _ => decide_eq_true_iff⟩

private theorem flag (inj : Function.Injective (fun w : J × Fin l => (left w.1 w.2, right w.1 w.2)))
    (idx : Blocks a J ≃ Fin b) (x : Fin a × D × Bool) (y : Fin a × D) :
    ∃ d : (Fin b × Fin l) ⊕ Bool, ∀ X : Fin b → BitString l,
      d.elim (fun p => X p.1 p.2) id = true ↔
      ∀ j i, (x.2.1,y.2) = (left j i, right j i) →
        x.2.2 = true → X (idx (x.1,y.1,j)) i = true := by
  classical
  by_cases h : ∃ j i, (x.2.1,y.2) = (left j i, right j i) ∧ x.2.2 = true
  · obtain ⟨j,i,e,v⟩ := h
    refine ⟨.inl (idx (x.1,y.1,j),i), fun X => ⟨?_,fun all => all j i e v⟩⟩
    intro bit j' i' e' _
    have same : (j,i) = (j',i') := inj (e.symm.trans e')
    cases same
    exact bit
  · exact ⟨.inr true,fun _ => ⟨fun _ j i e v => False.elim (h ⟨j,i,e,v⟩), fun _ => rfl⟩⟩

private theorem local_edge
    (inj : Function.Injective (fun w : J × Fin l => (left w.1 w.2, right w.1 w.2)))
    (idx : Blocks a J ≃ Fin b) (v w : Site a t u D J P A) :
    ∃ d : (Fin b × Fin l) ⊕ Bool, ∀ X : Fin b → BitString l,
      d.elim (fun p => X p.1 p.2) id = true ↔
      link left right col pair need (X ∘ idx) v w ∧
        link left right col pair need (X ∘ idx) w v := by
  rcases v with v|v|v|v <;> rcases w with w|w|w|w <;>
    simp only [link, true_and, and_true, Function.comp_apply]
  all_goals first | exact fixed | exact flag left right inj idx _ _


private def occupies (j : J) : Site a t u D J P A → Slot l t u P → Prop
  | L x, L i => x.2.1 = left j i
  | R x, R i => x.2 = right j i
  | C x, C i => x.1 = j ∧ part x.2 = i
  | U x, U i => x = i
  | _, _ => False

private def outside : Site a t u D J P A → E ⊕ E ⊕ Fin u → Prop
  | L x, .inl y => col x.2.1 = y
  | R x, .inr (.inl y) => col x.2 = y
  | U x, .inr (.inr y) => x = y
  | _, _ => False

private theorem color_inj {S V T : Type} {h : S → V} {adj : V → V → Prop}
    (cl : ∀ i j, i ≠ j → adj (h i) (h j)) (mark : V → T → Prop)
    (diff : ∀ v w z, mark v z → mark w z → adj v w → False)
    {f : S → T} (hf : ∀ i, mark (h i) (f i)) : Function.Injective f := by
  intro i j e
  by_contra ne
  exact diff _ _ (f j) (e ▸ hf i) (hf j) (cl _ _ ne)

private theorem has_control [Fintype E] [Finite P]
    (X : Blocks a J → BitString l)
    (h : Slot l t u P → Site a t u D J P A)
    (cl : ∀ i j, i ≠ j → link left right col pair need X (h i) (h j))
    (large : 2 * card E < t) :
    ∃ i j p, h i = C (j, p) := by
  classical
  let _ := Fintype.ofFinite P
  by_contra! empty
  have out (i) : ∃ z, outside col (h i) z := by
    rcases eq : h i with v|v|⟨j,p⟩|v
    · exact ⟨.inl _,rfl⟩
    · exact ⟨.inr (.inl _),rfl⟩
    · exact (empty i j p eq).elim
    · exact ⟨.inr (.inr _),rfl⟩
  choose f hf using out
  have inj := color_inj cl (outside col) (by
    rintro (v|v|v|v) (w|w|w|w) (i|i|i) <;> simp [outside,link] <;> grind) hf
  have cap := card_le_of_injective f inj
  simp only [Slot, Fintype.card_sum, Fintype.card_fin] at cap
  omega

private theorem full_slots [Finite P] (X : Blocks a J → BitString l)
    (h : Slot l t u P → Site a t u D J P A)
    (cl : ∀ i j, i ≠ j → link left right col pair need X (h i) (h j))
    {i j p} (ctrl : h i = C (j, p)) :
    ∃ H : Slot l t u P → Site a t u D J P A,
      (∀ s, occupies left right j (H s) s) ∧
      ∀ s t, s ≠ t → link left right col pair need X (H s) (H t) := by
  classical
  let _ := Fintype.ofFinite P
  have all (r) : ∃ z, occupies left right j (h r) z := by
    by_cases same : i = r
    · rw [← same,ctrl]
      exact ⟨C (part p),rfl,rfl⟩
    have e := cl i r same
    rw [ctrl] at e
    rcases eq : h r with v|v|v|v <;> rw [eq] at e
    · obtain ⟨_,i,hi,_⟩ := e
      exact ⟨L i,hi⟩
    · obtain ⟨i,hi⟩ := e
      exact ⟨R i,hi⟩
    · exact ⟨C (part v.2),e.1.symm,rfl⟩
    · exact ⟨U v,rfl⟩
  choose f hf using all
  have inj := color_inj cl (occupies left right j) (by
    rintro (v|v|v|v) (w|w|w|w) (i|i|i|i) <;> simp [occupies,link] <;> grind) hf
  let e := Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr ⟨inj,rfl⟩)
  refine ⟨h ∘ e.symm,fun s => ?_,fun s t ne => cl _ _ (e.symm.injective.ne ne)⟩
  have valid : occupies left right j (h (e.symm s)) (e (e.symm s)) := hf _
  rwa [e.apply_symm_apply] at valid


private theorem recover (X : Blocks a J → BitString l) (hl : 0 < l)
    (linj : ∀ j, Function.Injective (left j)) (j : J)
    (H : Slot l t u P → Site a t u D J P A)
    (occ : ∀ s, occupies left right j (H s) s)
    (cl : ∀ s t, s ≠ t → link left right col pair need X (H s) (H t)) :
    ∃ B, ∃ w : P → A, (∀ i k, pair i (w i) k (w k)) ∧ ∀ i k, need i (w i) k → X B k = true := by
  have ls (i : Fin l) : ∃ f z, H (L i) = L (f, left j i, z) := by
    have e := occ (L i)
    rcases eq : H (L i) with ⟨f,d,z⟩|v|v|v <;> rw [eq] at e <;> try contradiction
    exact ⟨f, z, by rw [show d = _ from e]⟩
  have rs (i : Fin l) : ∃ f, H (R i) = R (f, right j i) := by
    have e := occ (R i)
    rcases eq : H (R i) with v|⟨f,d⟩|v|v <;> rw [eq] at e <;> try contradiction
    exact ⟨f, by rw [show d = _ from e]⟩
  have cs (i : P) : ∃ w, H (C (.inr i)) = C (j, .inr (i,w)) := by
    have e := occ (C (.inr i))
    rcases eq : H (C (.inr i)) with v|v|⟨a,(d|⟨p,z⟩)⟩|v <;> rw [eq] at e <;>
      simp only [occupies, part, Sum.map_inl, Sum.map_inr, Sum.inr.injEq,
        reduceCtorEq, and_false] at e
    exact ⟨z,by rw [e.1,e.2]⟩
  choose f Z lf using ls
  choose h rh using rs
  choose w cw using cs
  let o : Fin l := ⟨0,hl⟩
  have check (i : P) (k : Fin l) :
      pair i (w i) i (w i) ∧ (need i (w i) k → Z k = true) := by
    have e := cl (C (.inr i)) (L k) (by simp)
    rw [cw,lf] at e
    obtain ⟨self,v,hv,reads⟩ := e
    exact ⟨self, (linj j hv).symm ▸ reads⟩
  refine ⟨(f o,h o,j),w,?_,?_⟩
  · intro i k
    by_cases ne : i = k
    · subst k
      exact (check i o).1
    have e := cl (C (.inr i)) (C (.inr k)) (by simp [ne])
    rw [cw,cw] at e
    exact e.2.2
  intro i k req
  have e := cl (L k) (R k) (by simp)
  rw [lf,rh] at e
  have bit : X (f k,h k,j) k = true := e j k rfl ((check i k).2 req)
  by_cases ne : k = o
  · rw [ne] at bit ⊢
    exact bit
  have same := cl (L k) (L o) (by simp [ne])
  have other := cl (R k) (R o) (by simp [ne])
  rw [lf,lf] at same
  rw [rh,rh] at other
  rwa [show f k = f o from same.1,show h k = h o from other.1] at bit


private def realize (X : Blocks a J → BitString l) (B : Blocks a J) (w : P → A) :
    Slot l t u P → Site a t u D J P A
  | L i => L (B.1, left B.2.2 i, X B i)
  | R i => R (B.2.1, right B.2.2 i)
  | C (.inl k) => C (B.2.2, .inl k)
  | C (.inr i) => C (B.2.2, .inr (i,w i))
  | U i => U i

private theorem realize_clique
    (lcol : ∀ j, Function.Injective (col ∘ left j)) (rcol : ∀ j, Function.Injective (col ∘ right j))
    (inj : Function.Injective (fun w : J × Fin l => (left w.1 w.2, right w.1 w.2)))
    (cross : ∀ j {i i' : Fin l}, i ≠ i' → ∀ j' v, (left j i, right j i') ≠ (left j' v, right j' v))
    (X : Blocks a J → BitString l) (B : Blocks a J) (w : P → A)
    (hp : ∀ i j, pair i (w i) j (w j)) (hn : ∀ i v, need i (w i) v → X B v = true) :
    ∀ x y : Slot l t u P, x ≠ y →
      link left right col pair need X (realize left right X B w x)
        (realize left right X B w y) := by
  have LR (i k : Fin l) (j : J) (v : Fin l)
      (eq : (left B.2.2 i,right B.2.2 k) = (left j v,right j v)) :
      X B i = true → X (B.1,B.2.1,j) v = true := by
    by_cases h : i = k
    · subst k
      have e : (B.2.2,i) = (j,v) := inj eq
      rw [← (Prod.mk.inj e).1,← (Prod.mk.inj e).2]
      exact id
    exact (cross _ h _ _ eq).elim
  have lc (j : J) {i k : Fin l} : col (left j i) = col (left j k) ↔ i = k := (lcol j).eq_iff
  have rc (j : J) {i k : Fin l} : col (right j i) = col (right j k) ↔ i = k := (rcol j).eq_iff
  rintro (i|i|(i|i)|i) (k|k|(k|k)|k) ne <;>
    simp only [realize, link, part, compatible, reads, hp, lc, rc,
      Sum.map_inl, Sum.map_inr, Sum.inr.injEq, Sum.inl.injEq, ne_eq, not_false_eq_true,
      true_and, and_true, reduceCtorEq, Prod.mk.injEq, and_imp] at ne ⊢
  all_goals first
    | exact ne
    | exact fun j v h₁ h₂ => LR _ _ j v (Prod.ext h₁ h₂)
    | exact ⟨_,rfl⟩
    | exact ⟨_,rfl,hn _ _⟩


/-- Finite clique packing for a relation with local symbol constraints. Each
of the `a²` group pairs supports one independent copy per induced matching.
The colouring `col` is injective on the endpoints of each matching side, so a
clique pays for colours instead of positions; `col = id` is always allowed.
The two inequalities pay for the clique size and for all remaining vertices,
respectively. With zero blocks, the projection gives the empty graph.
This form uses a certificate for `g` directly. -/
public theorem packs_clique {g : BooleanFunction l}
    [Fintype D] [Fintype E] [Fintype J] [Fintype P] [Fintype A]
    (hl : 0 < l) (left right : J → Fin l → D)
    (inj : Function.Injective (fun w : J × Fin l => (left w.1 w.2, right w.1 w.2)))
    (cross : ∀ j {i i' : Fin l}, i ≠ i' → ∀ j' v, (left j i, right j i') ≠ (left j' v, right j' v))
    (col : D → E) (lcol : ∀ j, Function.Injective (col ∘ left j))
    (rcol : ∀ j, Function.Injective (col ∘ right j))
    (pair : P → A → P → A → Prop) (need : P → A → Fin l → Prop)
    (cert : ∀ x, g x = true ↔ ∃ w : P → A,
      (∀ i j, pair i (w i) j (w j)) ∧ ∀ i v, need i (w i) v → x v = true)
    (target : 2 * l + card P + 2 * card E + 1 ≤ k)
    (space : 3 * a * card D + card J * (card P * card A + 2 * card E + 1) + k ≤ m) :
    Packs (clique m k) (a * a * card J) g := by
  classical
  by_cases empty : a * a * card J = 0
  · rw [empty]
    refine ⟨fun _ => Sum.inr false, fun X => ⟨?_, fun ⟨i, _⟩ => Fin.elim0 i⟩⟩
    intro h
    obtain ⟨s, hs⟩ := clique_eq_true_iff.mp h
    have hc := hs.card_eq
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    obtain ⟨u, hu, huv⟩ := s.exists_mem_ne (by omega) v
    exact (Bool.false_ne_true ((graph_adj huv).mp (hs.isClique hu hv huv))).elim
  have pos := Nat.pos_of_ne_zero empty
  have ha := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right pos)
  let : Nonempty J := Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_left pos)
  have linj (j) : Function.Injective (left j) := (lcol j).of_comp
  let t := 2 * card E + 1
  let u := k - (2 * l + card P + t)
  let V := Site a t u D J P A
  let S := Slot l t u P
  let idx : Blocks a J ≃ Fin (a * a * card J) :=
    Fintype.equivOfCardEq (by simp [Blocks, mul_assoc])
  obtain ⟨j⟩ := ‹Nonempty J›
  let _ : Nonempty V := ⟨L (⟨0,ha⟩,left j ⟨0,hl⟩,false)⟩
  have room : card V ≤ m := by
    simp only [V,Site,Control,card_sum,card_prod,card_bool,card_fin,u,t]
    rw [show card J * (2 * card E + 1 + card P * card A) =
      card J * (card P * card A + 2 * card E + 1) by ring]
    rw [show a * (card D * 2) = 2 * (a * card D) by ring]
    rw [Nat.mul_assoc 3] at space
    omega
  have total : card S = k := by
    simp only [S,Slot,card_sum,card_fin,u,t]
    omega
  apply clique_slots room total (fun X => link left right col pair need (X ∘ idx))
    _ (local_edge left right col pair need inj idx)
  · intro X
    constructor
    · rintro ⟨h,cl⟩
      obtain ⟨i,j,p,e⟩ := has_control left right col pair need _ h cl (Nat.lt_succ_self _)
      obtain ⟨H,occ,cl'⟩ := full_slots left right col pair need _ h cl e
      obtain ⟨B,w,hp,hn⟩ := recover left right col pair need _ hl linj j H occ cl'
      exact ⟨idx B,(cert _).mpr ⟨w,hp,hn⟩⟩
    · rintro ⟨i,hi⟩
      obtain ⟨B,rfl⟩ := idx.surjective i
      obtain ⟨w,hp,hn⟩ := (cert _).mp hi
      exact ⟨_,realize_clique left right col pair need lcol rcol inj cross (X ∘ idx) B w hp hn⟩
  · rintro X (v|v|v|v) <;> simp [link]

end
end Cslib.Circuits.Boolean.Signed
