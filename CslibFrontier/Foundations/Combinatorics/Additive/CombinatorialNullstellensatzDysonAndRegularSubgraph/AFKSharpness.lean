/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.CombinatorialNullstellensatzDysonAndRegularSubgraph.ChevalleyWarningAndAFK
public import CslibFrontier.Init

import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Finset.Option
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Sharpness Witnesses for Alon–Friedland–Kalai Regular Subgraphs

Strictly zero-`Real` and zero-`Complex` formalization of the two sharpness families for
Alon–Friedland–Kalai's regular subgraph theorem [AlonFriedlandKalai1984a]:

* A bipartite family on `2 q + 1 + C(2 q, q - 1)` vertices (`q ≥ 3`) with `(q - 1) |V| < |E|`
  and no edge-nonempty `q`-regular subgraph, showing that `maxDeg ≤ 2 q - 1` cannot be omitted.
* The wheel graph `W_6` on `Fin 6` (`maxDeg = 5`, `|E| = 10 = 2 |V| - 2`, no `3`-regular
  subgraph), showing that the edge threshold `2 |V| < |E|` is sharp.

## Main results

* `Cslib.Combinatorics.CombinatorialNullstellensatz.afk_sharpness_witnesses`

## References

* [N. Alon, S. Friedland, G. Kalai, *Regular subgraphs of almost regular
  graphs*][AlonFriedlandKalai1984a]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.CombinatorialNullstellensatz

open scoped BigOperators

private theorem edge_mem_of_card_incident_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)} (hsub : E ⊆ G.edgeFinset)
    {v : V} (hcard : (E.filter fun e => v ∈ e).card = G.degree v)
    {e : Sym2 V} (heG : e ∈ G.edgeFinset) (hve : v ∈ e) : e ∈ E := by
  have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hsub)
    (by rw [hcard, ← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree])
  exact (Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨heG, hve⟩)).left

private theorem card_filter_mem_pair_of_disj {α γ : Type*} [Fintype α] [DecidableEq γ]
    (f : α → γ) (hf : Function.Injective f) (a : α) (b : γ) (hfg : ∀ x : α, f x ≠ b) :
    (Finset.univ.filter fun x : α => f x ∈ s(f a, b)).card = 1 := by
  have hset : (Finset.univ.filter fun x : α => f x ∈ s(f a, b)) = {a} := by
    ext x
    simp [hf.eq_iff, hfg x]
  rw [hset, Finset.card_singleton]

private theorem hasRegularSubgraph_of_comap {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W)
    (G : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel (G.comap e).Adj] (q : ℕ)
    (hreg : HasRegularSubgraph (G.comap e) q) :
    HasRegularSubgraph G q := by
  rcases hreg with ⟨E, hne, hsub, hdeg⟩
  refine ⟨E.image (Sym2.map e), hne.image _, fun x hx => ?_, fun w => ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    induction x' using Sym2.ind with
    | _ u v => exact G.mem_edgeFinset.mpr ((G.comap e).mem_edgeFinset.mp (hsub hx'))
  · have hfilt : (E.image (Sym2.map e)).filter (fun x => w ∈ x) =
        (E.filter fun x => e.symm w ∈ x).image (Sym2.map e) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x', hx', rfl⟩, hwx⟩
        rcases Sym2.mem_map.mp hwx with ⟨a, ha, rfl⟩
        exact ⟨x', ⟨hx', by rwa [Equiv.symm_apply_apply]⟩, rfl⟩
      · rintro ⟨x', ⟨hx', hwx'⟩, rfl⟩
        exact ⟨⟨x', hx', rfl⟩, Sym2.mem_map.mpr ⟨e.symm w, hwx', Equiv.apply_symm_apply e w⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ (Sym2.map.injective e.injective)]
    exact hdeg (e.symm w)

private theorem sum_filter_eq_card_of_unique {α β : Type*} [Fintype α]
    (E : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)]
    (huniq : ∀ b ∈ E, (Finset.univ.filter fun a : α => P a b).card = 1) :
    (∑ a : α, (E.filter fun b => P a b).card) = E.card := by
  have hswap : (∑ a : α, (E.filter fun b => P a b).card) =
      ∑ b ∈ E, (Finset.univ.filter fun a : α => P a b).card := by
    sum_ring [Finset.card_filter]
  rw [hswap, Finset.sum_congr rfl huniq, Finset.sum_const, smul_eq_mul, mul_one]

private theorem sum_deg_eq_active_mul {α : Type*} [Fintype α]
    (d : α → ℕ) (q : ℕ) (hd : ∀ a : α, d a = 0 ∨ d a = q) :
    (∑ a : α, d a) = (Finset.univ.filter fun a : α => d a = q).card * q := by
  rw [← Finset.sum_filter_of_ne (fun a _ h => (hd a).resolve_left h)]
  simpa [Finset.sum_const, smul_eq_mul] using
    Finset.sum_congr rfl fun a (ha : a ∈ Finset.univ.filter fun a => d a = q) =>
      (Finset.mem_filter.mp ha).right

/-- Vertex type for the bipartite sharpness graph showing `maxDeg ≤ 2 q - 1` cannot be omitted in
`afk_primePow_regular_subgraph`. -/
private abbrev AfkBipRight (q : ℕ) :=
  {T : Finset (Fin (2 * q)) // T ∈ (Finset.univ : Finset (Fin (2 * q))).powersetCard (q - 1)}

private def afkBipAdj (q : ℕ) : Option (Fin (2 * q)) ⊕ AfkBipRight q →
    Option (Fin (2 * q)) ⊕ AfkBipRight q → Prop
  | Sum.inl _, Sum.inl _ => False
  | Sum.inl none, Sum.inr _ => True
  | Sum.inl (some x), Sum.inr T => x ∈ T.val
  | Sum.inr _, Sum.inl none => True
  | Sum.inr T, Sum.inl (some x) => x ∈ T.val
  | Sum.inr _, Sum.inr _ => False

private def afkBipGraph (q : ℕ) : SimpleGraph (Option (Fin (2 * q)) ⊕ AfkBipRight q) where
  Adj := afkBipAdj q
  symm := ⟨fun u v h => by rcases u with (_ | _) | _ <;> rcases v with (_ | _) | _ <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

private instance afkBipGraphDecidableRel (q : ℕ) : DecidableRel (afkBipGraph q).Adj
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inl none, Sum.inr _ => isTrue trivial
  | Sum.inl (some x), Sum.inr T => inferInstanceAs (Decidable (x ∈ T.val))
  | Sum.inr _, Sum.inl none => isTrue trivial
  | Sum.inr T, Sum.inl (some x) => inferInstanceAs (Decidable (x ∈ T.val))
  | Sum.inr _, Sum.inr _ => isFalse id

private theorem afkBipGraph_degree_inr {q : ℕ} (hq : 1 ≤ q) (T : AfkBipRight q) :
    (afkBipGraph q).degree (Sum.inr T) = q := by
  have hTcard : T.val.card = q - 1 := (Finset.mem_powersetCard.mp T.property).right
  rw [← (afkBipGraph q).card_neighborFinset_eq_degree]
  have hnei : (afkBipGraph q).neighborFinset (Sum.inr T) =
      insert (Sum.inl none) (T.val.image fun x => Sum.inl (some x)) := by
    ext u
    rw [SimpleGraph.mem_neighborFinset]
    rcases u with (_ | x) | _ <;> simp [afkBipGraph, afkBipAdj]
  rw [hnei, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj (Sum.inl.inj h)), hTcard]
  omega

private theorem afkBipGraph_edge_bip (q : ℕ) {e : Sym2 (Option (Fin (2 * q)) ⊕ AfkBipRight q)}
    (he : e ∈ (afkBipGraph q).edgeFinset) :
    ∃ (a : Option (Fin (2 * q))) (T : AfkBipRight q), e = s(Sum.inl a, Sum.inr T) := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (afkBipGraph q).Adj u v := (afkBipGraph q).mem_edgeFinset.mp he
    cases u with
    | inl a =>
      cases v with
      | inl _ => exact False.elim hadj
      | inr T => exact ⟨a, T, rfl⟩
    | inr T =>
      cases v with
      | inl a => exact ⟨a, T, Sym2.eq_swap⟩
      | inr _ => exact False.elim hadj

private theorem afkBipGraph_bip_sum (q : ℕ)
    (E : Finset (Sym2 (Option (Fin (2 * q)) ⊕ AfkBipRight q)))
    (hsub : E ⊆ (afkBipGraph q).edgeFinset) :
    (∑ a : Option (Fin (2 * q)), (E.filter fun e => Sum.inl a ∈ e).card) = E.card ∧
    (∑ T : AfkBipRight q, (E.filter fun e => Sum.inr T ∈ e).card) = E.card :=
  ⟨sum_filter_eq_card_of_unique E (fun (a : Option (Fin (2 * q))) e => Sum.inl a ∈ e) fun e he => by
      obtain ⟨a, T, rfl⟩ := afkBipGraph_edge_bip q (hsub he)
      exact card_filter_mem_pair_of_disj Sum.inl Sum.inl_injective a (Sum.inr T)
        (fun _ => Sum.inl_ne_inr),
   sum_filter_eq_card_of_unique E (fun (T : AfkBipRight q) e => Sum.inr T ∈ e) fun e he => by
      obtain ⟨a, T, rfl⟩ := afkBipGraph_edge_bip q (hsub he)
      rw [Sym2.eq_swap]
      exact card_filter_mem_pair_of_disj Sum.inr Sum.inr_injective T (Sum.inl a)
        (fun _ => Sum.inr_ne_inl)⟩

private theorem afkBipGraph_none_deg_eq {q : ℕ} (hq : 1 ≤ q)
    {E : Finset (Sym2 (Option (Fin (2 * q)) ⊕ AfkBipRight q))}
    (hsub : E ⊆ (afkBipGraph q).edgeFinset)
    (hdeg : ∀ v, (E.filter fun e => v ∈ e).card = 0 ∨ (E.filter fun e => v ∈ e).card = q) :
    let Ract : Finset (AfkBipRight q) :=
      Finset.univ.filter fun T => (E.filter fun e => Sum.inr T ∈ e).card = q
    (∀ T ∈ Ract, ∀ e ∈ (afkBipGraph q).edgeFinset, Sum.inr T ∈ e → e ∈ E) ∧
    (E.filter fun e => Sum.inl none ∈ e).card = Ract.card := by
  intro Ract
  have hRfull : ∀ T ∈ Ract, ∀ e ∈ (afkBipGraph q).edgeFinset, Sum.inr T ∈ e → e ∈ E :=
    fun T hT e heG hTe => edge_mem_of_card_incident_eq_degree hsub
      ((Finset.mem_filter.mp hT).right.trans (afkBipGraph_degree_inr hq T).symm) heG hTe
  refine ⟨hRfull, (Finset.card_bij (fun T _ => s(Sum.inl none, Sum.inr T)) ?_ ?_ ?_).symm⟩
  · intro T hT
    exact Finset.mem_filter.mpr ⟨hRfull T hT _ ((afkBipGraph q).mem_edgeFinset.mpr trivial)
      (Sym2.mem_mk_right _ _), Sym2.mem_mk_left _ _⟩
  · intro _ _ _ _ h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inr.inj h2
    · cases h1
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, hmem⟩
    obtain ⟨a, T, rfl⟩ := afkBipGraph_edge_bip q (hsub heE)
    rcases Sym2.mem_iff.mp hmem with h1 | h2
    · obtain rfl : a = none := (Sum.inl.inj h1).symm
      have hpos : 0 < (E.filter fun e => Sum.inr T ∈ e).card :=
        Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨heE, Sym2.mem_mk_right _ _⟩⟩
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, (hdeg (Sum.inr T)).resolve_left hpos.ne'⟩,
        rfl⟩
    · cases h2

private theorem afkBipGraph_not_hasRegularSubgraph {q : ℕ} (hq : 3 ≤ q) :
    ¬ HasRegularSubgraph (afkBipGraph q) q := by
  rintro ⟨E, hne, hsub, hdeg⟩
  let Ract : Finset (AfkBipRight q) :=
    Finset.univ.filter fun T => (E.filter fun e => Sum.inr T ∈ e).card = q
  let Lact : Finset (Option (Fin (2 * q))) :=
    Finset.univ.filter fun a => (E.filter fun e => Sum.inl a ∈ e).card = q
  obtain ⟨hRfull, hnone_deg⟩ := afkBipGraph_none_deg_eq (by omega) hsub hdeg
  have hR_sum := sum_deg_eq_active_mul (fun T => (E.filter fun e => Sum.inr T ∈ e).card) q
    (fun T => hdeg (Sum.inr T))
  have hL_sum := sum_deg_eq_active_mul (fun a => (E.filter fun e => Sum.inl a ∈ e).card) q
    (fun a => hdeg (Sum.inl a))
  have hRpos : 0 < Ract.card :=
    Nat.pos_of_mul_pos_right
      (hR_sum ▸ (afkBipGraph_bip_sum q E hsub).right.symm ▸ Finset.card_pos.mpr hne)
  have hRcard : Ract.card = q :=
    hnone_deg ▸ (hdeg (Sum.inl none)).resolve_left (hnone_deg ▸ hRpos.ne')
  have hLcard : Lact.card = q := Nat.eq_of_mul_eq_mul_right (show 0 < q by omega) <| by
    rw [← hL_sum, (afkBipGraph_bip_sum q E hsub).left, ← (afkBipGraph_bip_sum q E hsub).right,
      hR_sum, hRcard]
  have hnone_mem : (none : Option (Fin (2 * q))) ∈ Lact :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ none, by rw [hnone_deg, hRcard]⟩
  have hUcard : Lact.eraseNone.card = q - 1 := by
    rw [← Finset.card_image_of_injective _ (Option.some_injective _),
      Finset.image_some_eraseNone, Finset.card_erase_of_mem hnone_mem, hLcard]
  have hT_eq_U : ∀ T ∈ Ract, T.val = Lact.eraseNone := fun T hT => by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_)
      (by rw [(Finset.mem_powersetCard.mp T.property).right, hUcard])
    have heE : s(Sum.inl (some x), Sum.inr T) ∈ E :=
      hRfull T hT _ ((afkBipGraph q).mem_edgeFinset.mpr hx) (Sym2.mem_mk_right _ _)
    have hpos : 0 < (E.filter fun e => Sum.inl (some x) ∈ e).card :=
      Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨heE, Sym2.mem_mk_left _ _⟩⟩
    exact Finset.mem_eraseNone.mpr <| Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hdeg (Sum.inl (some x))).resolve_left hpos.ne'⟩
  obtain ⟨T₀, hT₀⟩ := Finset.card_pos.mp hRpos
  have hRle1 : Ract.card ≤ 1 := (Finset.card_le_card fun T hT =>
    Finset.mem_singleton.mpr (Subtype.ext ((hT_eq_U T hT).trans (hT_eq_U T₀ hT₀).symm))).trans_eq
      (Finset.card_singleton T₀)
  omega

private theorem afk_sharpness_bipartite {q : ℕ} (hq : 3 ≤ q) :
    ∃ (G : SimpleGraph (Fin (2 * q + 1 + (2 * q).choose (q - 1)))) (_ : DecidableRel G.Adj),
      (q - 1) * (2 * q + 1 + (2 * q).choose (q - 1)) < G.edgeFinset.card ∧
      ¬ HasRegularSubgraph G q := by
  have hcardV : Fintype.card (Option (Fin (2 * q)) ⊕ AfkBipRight q) =
      2 * q + 1 + (2 * q).choose (q - 1) := by
    simp [Fintype.card_sum, Fintype.card_option, Finset.card_powersetCard]
  have hE0_card : (afkBipGraph q).edgeFinset.card = q * (2 * q).choose (q - 1) := by
    rw [← (afkBipGraph_bip_sum q (afkBipGraph q).edgeFinset Finset.Subset.rfl).right]
    trans ∑ _T : AfkBipRight q, q
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [← (afkBipGraph q).incidenceFinset_eq_filter,
        (afkBipGraph q).card_incidenceFinset_eq_degree, afkBipGraph_degree_inr (by omega) T]
    · simp [Finset.sum_const, Finset.card_powersetCard, mul_comm]
  let e : Fin (2 * q + 1 + (2 * q).choose (q - 1)) ≃ Option (Fin (2 * q)) ⊕ AfkBipRight q :=
    (Fintype.equivFinOfCardEq hcardV).symm
  let _ : DecidableRel ((afkBipGraph q).comap e).Adj :=
    fun u v => inferInstanceAs (Decidable ((afkBipGraph q).Adj (e u) (e v)))
  refine ⟨(afkBipGraph q).comap e, inferInstance, ?_,
    fun hreg => afkBipGraph_not_hasRegularSubgraph hq (hasRegularSubgraph_of_comap e _ q hreg)⟩
  rw [(SimpleGraph.Iso.comap e (afkBipGraph q)).card_edgeFinset_eq, hE0_card]
  have hch_le : q * (2 * q - 1) ≤ (2 * q).choose (q - 1) := by
    have hch2 : (2 * q).choose 2 = q * (2 * q - 1) := by
      rw [Nat.choose_two_right, show 2 * q * (2 * q - 1) = 2 * (q * (2 * q - 1)) by ring,
        Nat.mul_div_cancel_left _ (by decide)]
    rw [← hch2]
    have hmono : ∀ r : ℕ, 2 ≤ r → r ≤ q - 1 → (2 * q).choose 2 ≤ (2 * q).choose r := by
      intro r h2 hr
      induction r, h2 using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih =>
        exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    exact hmono (q - 1) (by omega) le_rfl
  have hstrict : (q - 1) * (2 * q + 1) + 1 = q * (2 * q - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ 2 * q by omega]
    ring
  have hq_split : q * (2 * q).choose (q - 1) =
      (2 * q).choose (q - 1) + (q - 1) * (2 * q).choose (q - 1) := by
    zify [show 1 ≤ q by omega]
    ring
  have hmul_sub : (q - 1) * (2 * q + 1 + (2 * q).choose (q - 1)) =
      (q - 1) * (2 * q + 1) + (q - 1) * (2 * q).choose (q - 1) := by ring
  omega

/-- The wheel graph `W_6` on `Fin 6` (hub `0`, 5-cycle rim `1 - 2 - 3 - 4 - 5 - 1`). -/
private def wheel6Adj (u v : Fin 6) : Bool :=
  if u = v then false
  else if u = 0 || v = 0 then true
  else
    (u.val + 1 == v.val) || (v.val + 1 == u.val) ||
      (u.val == 1 && v.val == 5) || (u.val == 5 && v.val == 1)

private def wheel6Graph : SimpleGraph (Fin 6) where
  Adj u v := wheel6Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance wheel6DecidableRel : DecidableRel wheel6Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (wheel6Adj u v = true))

private theorem fin5_all_of_succ {P : Fin 5 → Prop}
    (hstep : ∀ k : Fin 5, P k → P (k + 1)) (h0 : ∃ k : Fin 5, P k) : ∀ k : Fin 5, P k := by
  have hreach : ∀ (m : ℕ) (k : Fin 5), P k → P (k + Fin.ofNat 5 m) := fun m => by
    induction m with
    | zero => exact fun k hk => by simpa using hk
    | succ m ih => exact fun k hk =>
        (Fin.ext (by simp [Fin.add_def, Nat.add_assoc]) :
          k + Fin.ofNat 5 (m + 1) = k + Fin.ofNat 5 m + 1) ▸ hstep (k + Fin.ofNat 5 m) (ih k hk)
  obtain ⟨k₀, hk₀⟩ := h0
  exact fun k =>
    (by rw [Fin.ofNat_eq_cast, Fin.cast_val_eq_self, add_sub_cancel] :
      k₀ + Fin.ofNat 5 (k - k₀).val = k) ▸ hreach (k - k₀).val k₀ hk₀

private theorem afk_sharpness_wheel6 :
    ∃ (W : SimpleGraph (Fin 6)) (_ : DecidableRel W.Adj),
      (∀ v : Fin 6, W.degree v ≤ 5) ∧ (∃ v : Fin 6, W.degree v = 5) ∧
      W.edgeFinset.card = 10 ∧ ¬ HasRegularSubgraph W 3 := by
  refine ⟨wheel6Graph, inferInstance, by decide, ⟨0, by decide⟩, by decide, ?_⟩
  rintro ⟨E, hne, hsub, hdeg⟩
  have hrim_deg : ∀ k : Fin 5, wheel6Graph.degree k.succ = 3 := by decide
  have hrim_adj : ∀ k : Fin 5, wheel6Graph.Adj k.succ (k + 1).succ := by decide
  have hspoke_adj : ∀ k : Fin 5, wheel6Graph.Adj k.succ 0 := by decide
  let P : Fin 6 → Prop := fun v => 0 < (E.filter fun e => v ∈ e).card
  have hrim_full : ∀ k : Fin 5, P k.succ → ∀ w : Fin 6, wheel6Graph.Adj k.succ w →
      s(k.succ, w) ∈ E := fun k hpos w hadj => edge_mem_of_card_incident_eq_degree hsub
    (((hdeg k.succ).resolve_left hpos.ne').trans (hrim_deg k).symm)
    (wheel6Graph.mem_edgeFinset.mpr hadj) (Sym2.mem_mk_left k.succ w)
  have hrim_some : ∃ k : Fin 5, P k.succ := by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : wheel6Graph.Adj u v := wheel6Graph.mem_edgeFinset.mp (hsub he)
      cases u using Fin.cases with
      | zero =>
        cases v using Fin.cases with
        | zero => exact absurd rfl hadj.ne
        | succ k => exact ⟨k, Finset.card_pos.mpr
            ⟨_, Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_right 0 k.succ⟩⟩⟩
      | succ k => exact ⟨k, Finset.card_pos.mpr
          ⟨_, Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_left k.succ v⟩⟩⟩
  have hall_rim : ∀ k : Fin 5, P k.succ := fin5_all_of_succ
    (fun k hpos => Finset.card_pos.mpr ⟨s(k.succ, (k + 1).succ), Finset.mem_filter.mpr
      ⟨hrim_full k hpos _ (hrim_adj k), Sym2.mem_mk_right _ _⟩⟩) hrim_some
  let spoke : Fin 5 → Sym2 (Fin 6) := fun k => s(0, k.succ)
  have hspokes : Finset.univ.image spoke ⊆ E.filter (fun e => (0 : Fin 6) ∈ e) := fun e he => by
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    have hs : s(k.succ, 0) ∈ E := hrim_full k (hall_rim k) 0 (hspoke_adj k)
    rw [Sym2.eq_swap] at hs
    exact Finset.mem_filter.mpr ⟨hs, Sym2.mem_mk_left 0 k.succ⟩
  have h5le : 5 ≤ (E.filter fun e => (0 : Fin 6) ∈ e).card := by
    have hinj : Function.Injective spoke := fun a b h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.succ_injective _ h2
      · exact absurd h1.symm (Fin.succ_ne_zero b)
    have hcard5 : (Finset.univ.image spoke).card = 5 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact le_of_eq_of_le hcard5.symm (Finset.card_le_card hspokes)
  rcases hdeg 0 with h0 | h3 <;> omega

/-- Sharpness witnesses for Alon–Friedland–Kalai [AlonFriedlandKalai1984a]: (1) for every `q ≥ 3`,
a finite simple bipartite graph on `2 q + 1 + C(2 q, q - 1)` vertices (`22` vertices and
`45 > 44 = 2 · 22` edges at `q = 3`) has `(q - 1) |V| < |E|` yet NO edge-nonempty `q`-regular
subgraph, proving `maxDeg ≤ 2 q - 1` cannot be dropped; (2) the wheel `W_6` on `Fin 6` has
`maxDeg = 5 = 2 · 3 - 1`, `10 = 2 |V| - 2` edges, and NO edge-nonempty `3`-regular subgraph. -/
theorem afk_sharpness_witnesses :
    (∀ {q : ℕ}, 3 ≤ q →
      ∃ (G : SimpleGraph (Fin (2 * q + 1 + (2 * q).choose (q - 1)))) (_ : DecidableRel G.Adj),
        (q - 1) * (2 * q + 1 + (2 * q).choose (q - 1)) < G.edgeFinset.card ∧
        ¬ HasRegularSubgraph G q) ∧
    ∃ (W : SimpleGraph (Fin 6)) (_ : DecidableRel W.Adj),
      (∀ v : Fin 6, W.degree v ≤ 5) ∧ (∃ v : Fin 6, W.degree v = 5) ∧
      W.edgeFinset.card = 10 ∧ ¬ HasRegularSubgraph W 3 :=
  ⟨fun hq => afk_sharpness_bipartite hq, afk_sharpness_wheel6⟩

end Cslib.Combinatorics.CombinatorialNullstellensatz
