/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

/-!
# Binary fan-in trees, avoiding paths, and in-degree helpers for Paul–Tarjan–Celoni

Shared graph-construction primitives used across the superconcentrator, pebbling-trace, recursive
DAG, and target-tree layers of the Paul–Tarjan–Celoni lower bound:

* `AvoidingPath`: directed paths avoiding a forbidden vertex set `U`.
* `fanInTarget`, `map_fanInTarget`: `1`-based heap binarization of an `n`-leaf fan-in tree into
  in-degree-`≤ 2` internal nodes (`Fin (n - 1)`) and leaves (`Fin n`), with `fanInAvoiding`,
  `acc_fanIn`, and `ncard_fanInTarget_le_two`.
* `acc_of_embed`, `ncard_subset_pair_le`, `ncard_eq_le_two`, `ncard_pred_eq_empty_le`,
  `ncard_equiv_preimage_le`, `ncard_image_subset_le`, `card_filter_exists_le`, and
  `exists_clean_of_card_lt`: accessibility, in-degree-`≤ 2`, and injective-fiber cardinality
  bounds.
-/

public section

namespace Cslib.Pebbling.PaulTarjanCeloni

/-- A directed path in `G` from `u` to `v` that visits no vertex in `U`. -/
inductive AvoidingPath {V : Type*} (G : Digraph V) (U : Finset V) : V → V → Prop where
  /-- Zero-length path at an unblocked vertex. -/
  | here {u : V} (hu : u ∉ U) : AvoidingPath G U u u
  /-- Single directed edge from an unblocked vertex followed by an avoiding path. -/
  | step {u v w : V} (hu : u ∉ U) (huv : G.Adj u v) (hp : AvoidingPath G U v w) :
      AvoidingPath G U u w

/-- Concatenation of two `U`-avoiding paths. -/
theorem AvoidingPath.trans {V : Type*} {G : Digraph V} {U : Finset V} {u v w : V}
    (h1 : AvoidingPath G U u v) (h2 : AvoidingPath G U v w) : AvoidingPath G U u w := by
  induction h1 with
  | here _ => exact h2
  | step hu huv _ ih => exact .step hu huv (ih h2)

/-- The start vertex of a `U`-avoiding path does not lie in `U`. -/
theorem AvoidingPath.source_notMem {V : Type*} {G : Digraph V} {U : Finset V}
    {u v : V} (hp : AvoidingPath G U u v) : u ∉ U := by
  cases hp <;> assumption

/-- The end vertex of a `U`-avoiding path does not lie in `U`. -/
theorem AvoidingPath.target_notMem {V : Type*} {G : Digraph V} {U : Finset V}
    {u v : V} (hp : AvoidingPath G U u v) : v ∉ U := by
  induction hp with
  | here hu => exact hu
  | step _ _ _ ih => exact ih

/-- Push an avoiding path forward along a graph homomorphism whose preimage of `U'` lies in `U`. -/
theorem AvoidingPath.map {V W : Type*} {G : Digraph V} {H : Digraph W}
    {U : Finset V} {U' : Finset W} (f : V → W)
    (hAdj : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    (hU : ∀ a, f a ∈ U' → a ∈ U) {u v : V} (hp : AvoidingPath G U u v) :
    AvoidingPath H U' (f u) (f v) := by
  induction hp with
  | here hu => exact .here fun hmem => hu (hU _ hmem)
  | step hu huv _ ih => exact .step (fun hmem => hu (hU _ hmem)) (hAdj _ _ huv) ih

/-- Transport an avoiding path along an equivalence `e : V ≃ W` relabeling vertices. -/
theorem AvoidingPath.map_equiv {V W : Type*} [DecidableEq V] {r : V → V → Prop}
    (e : V ≃ W) {U : Finset W} {u v : V}
    (hp : AvoidingPath ⟨r⟩ (U.image e.symm) u v) :
    AvoidingPath ⟨fun a b => r (e.symm a) (e.symm b)⟩ U (e u) (e v) :=
  AvoidingPath.map e (H := ⟨fun a b => r (e.symm a) (e.symm b)⟩) (U := U.image e.symm) (U' := U)
    (fun _ _ hab => by simpa only [Equiv.symm_apply_apply] using hab)
    (fun a ha => Finset.mem_image.2 ⟨e a, ha, e.symm_apply_apply a⟩) hp

/-- `1`-based heap child inside an `n`-leaf complete binary fan-in tree (`Fin (n - 1)` internal
nodes indexed `1 .. n - 1` via `h.1 + 1`, and `Fin n` leaves). -/
private def fanInChild (n : ℕ) (h : Fin (n - 1)) (b : Bool) : Fin (n - 1) ⊕ Fin n :=
  if hc : 2 * (h.val + 1) + (if b then 1 else 0) < n then
    .inl ⟨2 * (h.val + 1) + (if b then 1 else 0) - 1, by omega⟩
  else
    .inr ⟨2 * (h.val + 1) + (if b then 1 else 0) - n, by
      have := h.isLt
      split_ifs <;> omega⟩

/-- The `bit`-th child of internal node `h` in an `n`-leaf binary fan-in tree mapped into `V` via
internal embedding `node` and leaf embedding `leaf`. -/
def fanInTarget {V : Type*} (n : ℕ) (node : Fin (n - 1) → V) (leaf : Fin n → V)
    (h : Fin (n - 1)) (bit : Bool) : V :=
  Sum.elim node leaf (fanInChild n h bit)

/-- Applying `f` to a `fanInTarget` child equals `fanInTarget` on the mapped embeddings. -/
theorem map_fanInTarget {V W : Type*} (f : V → W) (n : ℕ)
    (node : Fin (n - 1) → V) (leaf : Fin n → V) (h : Fin (n - 1)) (bit : Bool) :
    f (fanInTarget n node leaf h bit) =
      fanInTarget n (fun h' => f (node h')) (fun b' => f (leaf b')) h bit := by
  dsimp only [fanInTarget]
  cases fanInChild n h bit <;> rfl

private theorem fanInChild_inl_lt {n : ℕ} {h h' : Fin (n - 1)} {b : Bool}
    (heq : fanInChild n h b = .inl h') : h.val < h'.val := by
  dsimp only [fanInChild] at heq
  by_cases hc : 2 * (h.val + 1) + (if b then 1 else 0) < n
  · simp only [hc, ↓reduceDIte, Sum.inl.injEq] at heq
    rw [← heq]
    dsimp only
    omega
  · simp only [hc, ↓reduceDIte, reduceCtorEq] at heq

private theorem fanInChild_parent {n c : ℕ} (hc1 : 2 ≤ c) (hc2 : c < 2 * n) :
    fanInChild n ⟨c / 2 - 1, by omega⟩ (decide (c % 2 = 1)) =
      if hc : c < n then .inl ⟨c - 1, by omega⟩ else .inr ⟨c - n, by omega⟩ := by
  dsimp only [fanInChild]
  have hval : 2 * (c / 2 - 1 + 1) + (if decide (c % 2 = 1) = true then 1 else 0) = c := by
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  simp only [hval]

private theorem fanInAvoiding_aux {V : Type*} {G : Digraph V} {U : Finset V}
    {n : ℕ} (hn : 2 ≤ n) (embedIn : Fin (n - 1) → V) (embedLeaf : Fin n → V)
    (hstep : ∀ h : Fin (n - 1), ∀ b : Bool,
      G.Adj (fanInTarget n embedIn embedLeaf h b) (embedIn h))
    (hU : ∀ h : Fin (n - 1), embedIn h ∉ U)
    (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c < 2 * n)
    (hleaf : ∀ hnot : ¬ c < n, embedLeaf ⟨c - n, by omega⟩ ∉ U) :
    AvoidingPath G U
      (if hc : c < n then embedIn ⟨c - 1, by omega⟩ else embedLeaf ⟨c - n, by omega⟩)
      (embedIn ⟨0, by omega⟩) := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    by_cases h1 : c = 1
    · subst h1
      simp only [show 1 < n by omega, ↓reduceDIte]
      exact .here (hU _)
    · have hp_lt : c / 2 < n := by omega
      have ihp := ih (c / 2) (Nat.div_lt_self (by omega) (by decide)) (by omega) (by omega)
        (fun hnot => absurd hp_lt hnot)
      simp only [hp_lt, ↓reduceDIte] at ihp
      have hadj := hstep ⟨c / 2 - 1, by omega⟩ (decide (c % 2 = 1))
      dsimp only [fanInTarget] at hadj
      rw [fanInChild_parent (n := n) (by omega) hc2] at hadj
      split_ifs with hc
      · simp only [hc, ↓reduceDIte, Sum.elim_inl] at hadj
        exact .step (hU _) hadj ihp
      · simp only [hc, ↓reduceDIte, Sum.elim_inr] at hadj
        exact .step (hleaf hc) hadj ihp

/-- An unblocked leaf in an `n`-leaf fan-in tree with unblocked internal nodes has a `U`-avoiding
path to the tree root `embedIn 0`. -/
theorem fanInAvoiding {V : Type*} {G : Digraph V} {U : Finset V}
    {n : ℕ} (hn : 2 ≤ n) (embedIn : Fin (n - 1) → V) (embedLeaf : Fin n → V)
    (hstep : ∀ h : Fin (n - 1), ∀ b : Bool,
      G.Adj (fanInTarget n embedIn embedLeaf h b) (embedIn h))
    (hU : ∀ h : Fin (n - 1), embedIn h ∉ U)
    (l : Fin n) (hlU : embedLeaf l ∉ U) :
    AvoidingPath G U (embedLeaf l) (embedIn ⟨0, by omega⟩) := by
  have haux := fanInAvoiding_aux hn embedIn embedLeaf hstep hU (n + l.val)
    (by omega) (by omega) fun _ => by simpa only [Nat.add_sub_cancel_left, Fin.eta] using hlU
  simp only [show ¬ n + l.val < n by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] at haux
  exact haux

/-- Every internal node of an `n`-leaf binary fan-in tree is accessible once all leaves are. -/
theorem acc_fanIn {V : Type*} (adj : V → V → Prop) (n : ℕ)
    (node : Fin (n - 1) → V) (leaf : Fin n → V)
    (hstep : ∀ u h, adj u (node h) → ∃ bit : Bool, u = fanInTarget n node leaf h bit)
    (hleaf : ∀ b, Acc adj (leaf b)) (h : Fin (n - 1)) : Acc adj (node h) := by
  suffices ∀ k (h : Fin (n - 1)), n - 1 - h.val = k → Acc adj (node h) from this _ h rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro h hk
    refine Acc.intro _ fun u hu => ?_
    rcases hstep u h hu with ⟨bit, rfl⟩
    dsimp only [fanInTarget]
    cases hfc : fanInChild n h bit with
    | inl h' =>
      have := fanInChild_inl_lt hfc
      exact ih (n - 1 - h'.val) (by omega) h' rfl
    | inr b' => exact hleaf b'

/-- Lift accessibility along an embedding of a well-founded subgraph whose external incoming
predecessors are already accessible. -/
theorem acc_of_embed {V W : Type*} {adjV : V → V → Prop} {adjW : W → W → Prop}
    (hwf : WellFounded adjW) (embed : W → V)
    (hpred : ∀ u w, adjV u (embed w) → (∃ u', u = embed u' ∧ adjW u' w) ∨ Acc adjV u)
    (w : W) : Acc adjV (embed w) := by
  induction w using hwf.induction with
  | _ w ih =>
    refine Acc.intro _ fun u hu => ?_
    rcases hpred u w hu with ⟨u', rfl, hu'⟩ | hacc
    · exact ih u' hu'
    · exact hacc

/-- A set contained in a two-element set `{a, b}` has `ncard ≤ 2`. -/
theorem ncard_subset_pair_le {V : Type*} {s : Set V} {a b : V}
    (h : s ⊆ {a, b}) : s.ncard ≤ 2 :=
  (Set.ncard_le_ncard h (Set.Finite.insert a (Set.finite_singleton b))).trans
    ((Set.ncard_insert_le a {b}).trans (by rw [Set.ncard_singleton]))

/-- A predecessor set contained in a singleton `{a}` has `ncard ≤ 2`. -/
theorem ncard_eq_le_two {V : Type*} {P : V → Prop} {a : V} (h : ∀ u, P u → u = a) :
    {u | P u}.ncard ≤ 2 :=
  ncard_subset_pair_le (a := a) (b := a) fun u hu => Or.inl (h u hu)

/-- An empty predecessor set has `ncard ≤ k`. -/
theorem ncard_pred_eq_empty_le {V : Type*} {P : V → Prop} {k : ℕ} (h : ∀ u, ¬ P u) :
    {u | P u}.ncard ≤ k := by
  rw [Set.eq_empty_of_forall_notMem h, Set.ncard_empty]
  exact Nat.zero_le _

/-- Every internal fan-in node whose predecessors are its two `fanInTarget` children has
in-degree at most `2`. -/
theorem ncard_fanInTarget_le_two {V : Type*} {deg : ℕ} (node : Fin (deg - 1) → V)
    (leaf : Fin deg → V) (h : Fin (deg - 1)) (P : V → Prop)
    (hsub : ∀ u, P u → ∃ bit : Bool, u = fanInTarget deg node leaf h bit) :
    {u | P u}.ncard ≤ 2 :=
  ncard_subset_pair_le (a := fanInTarget deg node leaf h false)
    (b := fanInTarget deg node leaf h true) fun u hu => by
      rcases hsub u hu with ⟨bit, rfl⟩
      cases bit <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Transfer a predecessor-count bound along a vertex relabeling equivalence `e : V ≃ W`. -/
theorem ncard_equiv_preimage_le {V W : Type*} (e : V ≃ W) (r : V → V → Prop)
    (v : W) {k : ℕ} (h : {u | r u (e.symm v)}.ncard ≤ k) :
    {u | r (e.symm u) (e.symm v)}.ncard ≤ k := by
  have himg : {u | r (e.symm u) (e.symm v)} = e '' {u' | r u' (e.symm v)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hu => ⟨e.symm u, hu, e.apply_symm_apply u⟩,
      fun ⟨_, hu', heq⟩ => heq ▸ by simpa only [e.symm_apply_apply] using hu'⟩
  rwa [himg, Set.ncard_image_of_injective _ e.injective]

/-- Bound `S.ncard` by `T.ncard` whenever `S` lies in the image of a finite `T` under an injective
map `f`. -/
theorem ncard_image_subset_le {V W : Type*} [Finite W]
    (f : W → V) (hf : Function.Injective f) (S : Set V) (T : Set W)
    (hsub : S ⊆ f '' T) {k : ℕ} (hk : T.ncard ≤ k) : S.ncard ≤ k :=
  (Set.ncard_le_ncard hsub (Set.Finite.image f (Set.toFinite T))).trans
    (by rwa [Set.ncard_image_of_injective _ hf])

/-- If `f : ∀ a, β a → γ` has disjoint images across distinct indices `a`, then at most `U.card`
elements `a ∈ S` have some witness `f a b ∈ U`. -/
theorem card_filter_exists_le {α γ : Type*} {β : α → Type*}
    (S : Finset α) (U : Finset γ) (f : ∀ a, β a → γ)
    [DecidablePred fun a => ∃ b, f a b ∈ U]
    (hf : ∀ a₁ a₂ b₁ b₂, f a₁ b₁ = f a₂ b₂ → a₁ = a₂) :
    (S.filter fun a => ∃ b, f a b ∈ U).card ≤ U.card := by
  classical
  let T := S.filter fun a => ∃ b, f a b ∈ U
  rw [← Finset.card_attach (s := T)]
  refine Finset.card_le_card_of_injOn
    (fun a : {x // x ∈ T} => f a.val (Classical.choose (Finset.mem_filter.1 a.property).2))
    (fun a _ => Classical.choose_spec (Finset.mem_filter.1 a.property).2)
    fun _ _ _ _ h => Subtype.ext (hf _ _ _ _ h)

/-- If `f : ∀ a, β a → γ` has disjoint images across distinct indices `a` and `U.card < S.card`,
some `a ∈ S` has no witness `f a b ∈ U`. -/
theorem exists_clean_of_card_lt {α γ : Type*} {β : α → Type*}
    (S : Finset α) (U : Finset γ) (f : ∀ a, β a → γ)
    (hf : ∀ a₁ a₂ b₁ b₂, f a₁ b₁ = f a₂ b₂ → a₁ = a₂)
    (hUS : U.card < S.card) : ∃ a ∈ S, ∀ b, f a b ∉ U := by
  classical
  by_contra hnone
  push Not at hnone
  have hbad := card_filter_exists_le S U f hf
  have hsub : S ⊆ S.filter fun a => ∃ b, f a b ∈ U := fun a ha =>
    Finset.mem_filter.2 ⟨ha, hnone a ha⟩
  have := Finset.card_le_card hsub
  omega

end Cslib.Pebbling.PaulTarjanCeloni
