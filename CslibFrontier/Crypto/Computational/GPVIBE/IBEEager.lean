/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GPVIBE.IBESlot

import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# GPV '08 IBE Trapdoor-Free Simulator and LWE Reduction (`GamePreSlot Unif → LWE`)

This module defines the `noncomputable` eager non-target simulator and the explicit
`noncomputable` `(m + 1)`-sample Decision-LWE distinguisher `gpvIBELWEAdv` for the idealized
Gentry–Peikert–Vaikuntanathan Dual-Regev IBE step ([GentryPeikertVaikuntanathan2008]),
proving that the bit-guessing advantage of `gpvIBEGamePreSlot` with uniform target digests is at
most `2 * gpvIBELWEProb η q_1 D adv`.

Uniform strict-PPT `IsPPT` realization of `gpvIBELWEAdv` and `DecisionLWE` lifting are provided
in `CslibFrontier.Crypto.Computational.GPVIBE.{WordOracle,Concrete}`; `#13801` items 2–3 remain
deferred alongside #6861, #1213, and #640.

## Main definitions

* `gpvIBESimPhase`: shared two-phase eager-simulator game runner parameterized by the challenge
  ciphertext sampler `mkCt`.
* `gpvIBELWEAdv`: direct `(m + 1)`-sample Decision-LWE distinguisher taking a challenge matrix
  `M ∈ ℤ_{2^w}^{(m + 1) × (n + 1)}` and outputting `guess ^^ bit`.
* `gpvIBELWEProb`: concrete `(m + 1)`-sample Decision-LWE distinguishing advantage of
  `gpvIBELWEAdv`.

## Main results

* `gpvIBE_preSlot_unif_to_lwe_le`: reduces the advantage of `gpvIBEGamePreSlot` with uniform
  target digests to `2 * gpvIBELWEProb η q_1 D adv`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008].
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVSignature
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Simulator Cache and PMF Handlers -/

/-- Simulator cache mapping each queried identity to `(H(id), Option (sk_id))`, with `none` for
the guessed target slot. -/
abbrev GPVIBESimCache (n m w : ℕ) (ID : Type) :=
  List (ID × ((Fin n → ZMod (2 ^ w)) × Option (Fin m → ℤ)))

section EagerSim

variable {n m w η q_1 : ℕ} {ID : Type} [DecidableEq ID]

private noncomputable def gpvEntryOpt (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool)
    (id : ID) (u : Fin n → ZMod (2 ^ w)) (pos : ℕ) : PMF (Option (Fin m → ℤ)) :=
  if isTarget id pos then PMF.pure none
  else match kCache.lookup id with
    | some e => PMF.pure (some e)
    | none => (gpvCondPre D A u).map some

private noncomputable def gpvExpandSimCache (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool) :
    List (ID × (Fin n → ZMod (2 ^ w))) → PMF (GPVIBESimCache n m w ID)
  | [] => PMF.pure []
  | (id, u) :: tl =>
    (gpvEntryOpt D A kCache isTarget id u tl.length).bind fun opt =>
      (gpvExpandSimCache D A kCache isTarget tl).map fun c' => (id, (u, opt)) :: c'

private theorem gpvExpandSimCache_props (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool)
    (hCache : List (ID × (Fin n → ZMod (2 ^ w))))
    {c' : GPVIBESimCache n m w ID}
    (hc' : c' ∈ (gpvExpandSimCache D A kCache isTarget hCache).support) :
    c'.map Prod.fst = hCache.map Prod.fst ∧
    c'.length = hCache.length ∧
    ∀ id, (c'.lookup id).map Prod.fst = hCache.lookup id := by
  induction hCache generalizing c' with
  | nil => supp_cases hc' [gpvExpandSimCache]; simp
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    supp_cases hc' [gpvExpandSimCache] with ⟨opt, -, tl', htl', rfl⟩
    obtain ⟨hmap, hlen, hlook⟩ := ih htl'
    exact ⟨by simp [hmap], by simp [hlen], fun id => by
      cases h : (id == k) <;> simp [List.lookup_cons, h, hlook id]⟩

private theorem gpvExpandSimCache_cons_kCache_not_mem (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool)
    {hCache : List (ID × (Fin n → ZMod (2 ^ w)))} {id : ID} (hnot : id ∉ hCache.map Prod.fst)
    (e : Fin m → ℤ) :
    gpvExpandSimCache D A ((id, e) :: kCache) isTarget hCache =
      gpvExpandSimCache D A kCache isTarget hCache := by
  induction hCache with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [gpvExpandSimCache, gpvEntryOpt, List.lookup_cons,
      beq_false_of_ne (Ne.symm hnot.1), ih hnot.2]

private theorem gpvExpandSimCache_extract_pullout (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool)
    {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    (hnd : (hCache.map Prod.fst).Nodup) {id : ID} {u : Fin n → ZMod (2 ^ w)}
    (hlook : hCache.lookup id = some u) (hkl : kCache.lookup id = none)
    (hnotT : ∀ pref suff, hCache = pref ++ (id, u) :: suff → isTarget id suff.length = false) :
    (gpvCondPre D A u).bind (fun e =>
        (gpvExpandSimCache D A ((id, e) :: kCache) isTarget hCache).map (e, ·)) =
      (gpvExpandSimCache D A kCache isTarget hCache).map fun c' =>
        (match c'.lookup id with | some (_, some e) => e | _ => 0, c') := by
  induction hCache with
  | nil => cases hlook
  | cons hd tl ih =>
    rcases hd with ⟨k, u₀⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup_cons] at hlook
    cases hbeq : (id == k) <;> rw [hbeq] at hlook
    · have hih := ih hnd.2 hlook (fun pref suff heq => hnotT ((k, u₀) :: pref) suff (by simp [heq]))
      simp only [gpvExpandSimCache, gpvEntryOpt, List.lookup_cons,
        beq_false_of_ne (Ne.symm (by simpa using hbeq)), PMF.map_bind]
      rw [PMF.bind_comm]
      exact PMF.bind_congr_on_support _ _ _ fun opt _ => by
        simpa [pmf_norm, List.lookup_cons, hbeq] using
          congrArg (PMF.map (Prod.map _root_.id ((k, (u₀, opt)) :: ·))) hih
    · obtain ⟨rfl, rfl⟩ : id = k ∧ u₀ = u := ⟨eq_of_beq hbeq, Option.some.inj hlook⟩
      simp only [gpvExpandSimCache, gpvEntryOpt, hnotT [] tl rfl, Bool.false_eq_true, ↓reduceIte,
        hkl, List.lookup_cons, beq_self_eq_true,
        gpvExpandSimCache_cons_kCache_not_mem D A kCache isTarget hnd.1, pmf_norm]

private theorem gpvExpandSimCache_lookup_spec (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool)
    {hCache : List (ID × (Fin n → ZMod (2 ^ w)))} {id : ID} {u : Fin n → ZMod (2 ^ w)}
    (hlook : hCache.lookup id = some u) {c' : GPVIBESimCache n m w ID}
    (hc' : c' ∈ (gpvExpandSimCache D A kCache isTarget hCache).support) :
    ∃ pref suff, hCache = pref ++ (id, u) :: suff ∧
      (isTarget id suff.length = true → c'.lookup id = some (u, none)) ∧
      (isTarget id suff.length = false →
        ∃ e, c'.lookup id = some (u, some e) ∧ ∀ e₀, kCache.lookup id = some e₀ → e = e₀) := by
  induction hCache generalizing c' with
  | nil => cases hlook
  | cons hd tl ih =>
    rcases hd with ⟨k, u₀⟩
    supp_cases hc' [gpvExpandSimCache] with ⟨opt, hopt, tl', htl', rfl⟩
    cases hbeq : (id == k) <;> simp only [List.lookup_cons, hbeq] at hlook
    · obtain ⟨pref, suff, htl_eq, ht, hf⟩ := ih hlook htl'
      exact ⟨(k, u₀) :: pref, suff, by simp [htl_eq],
        fun h => by simp [List.lookup_cons, hbeq, ht h],
        fun h => let ⟨e, he, hEq⟩ := hf h; ⟨e, by simp [List.lookup_cons, hbeq, he], hEq⟩⟩
    · obtain ⟨rfl, rfl⟩ : id = k ∧ u₀ = u := ⟨eq_of_beq hbeq, Option.some.inj hlook⟩
      refine ⟨[], tl, rfl, fun ht => by supp_cases hopt [gpvEntryOpt, ht]; simp, fun hf => ?_⟩
      cases hkl : kCache.lookup id <;>
        simp only [gpvEntryOpt, hf, Bool.false_eq_true, ↓reduceIte, hkl] at hopt <;>
        supp_cases hopt <;> exact ⟨‹_›, by simp, fun _ he => by simp_all⟩

private theorem gpvExpandSimCache_congr (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (kCache : List (ID × (Fin m → ℤ)))
    {t₁ t₂ : ID → ℕ → Bool} {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    (heq : ∀ pref id u suff, hCache = pref ++ (id, u) :: suff →
      t₁ id suff.length = t₂ id suff.length) :
    gpvExpandSimCache D A kCache t₁ hCache = gpvExpandSimCache D A kCache t₂ hCache := by
  induction hCache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    simp only [gpvExpandSimCache, gpvEntryOpt, heq [] k u tl rfl,
      ih fun pref id u' suff h => heq ((k, u) :: pref) id u' suff (by simp [h])]

/-- Stage-1 trapdoor-free `PMF` simulator handler embedding `uStar` at slot `iStar`. -/
@[expose] noncomputable def gpvIBESimHandler1PMF (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uStar : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) :
    (q : ID ⊕ ID) → StateT (GPVIBESimCache n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inr id => fun (cache, aborted) =>
    match cache.lookup id with
    | some (u, _) => PMF.pure (u, (cache, aborted))
    | none =>
      if cache.length = iStar.val then PMF.pure (uStar, ((id, (uStar, none)) :: cache, aborted))
      else D.map fun e => (gpvSyndromeOf A e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))
  | .inl id => fun (cache, aborted) =>
    match cache.lookup id with
    | some (_, some e) => PMF.pure (e, (cache, aborted))
    | some (_, none) => PMF.pure (0, (cache, true))
    | none =>
      if cache.length = iStar.val then PMF.pure (0, ((id, (uStar, none)) :: cache, true))
      else D.map fun e => (e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))

/-- Stage-2 trapdoor-free `PMF` simulator handler aborting on `Extract(idStar)`. -/
@[expose] noncomputable def gpvIBESimHandler2PMF (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID) :
    (q : ID ⊕ ID) → StateT (GPVIBESimCache n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inr id => fun (cache, aborted) =>
    match cache.lookup id with
    | some (u, _) => PMF.pure (u, (cache, aborted))
    | none => D.map fun e =>
      (gpvSyndromeOf A e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))
  | .inl id => fun (cache, aborted) =>
    if id = idStar then PMF.pure (0, (cache, true))
    else match cache.lookup id with
      | some (_, some e) => PMF.pure (e, (cache, aborted))
      | some (_, none) => PMF.pure (0, (cache, true))
      | none => D.map fun e => (e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))

private theorem gpvIsTargetKey_eq_suff {hC : List (ID × (Fin n → ZMod (2 ^ w)))}
    (hnd : (hC.map Prod.fst).Nodup) (iStar : Fin (q_1 + 1)) {id u pref suff}
    (heq : hC = pref ++ (id, u) :: suff) :
    gpvIsTargetKey hC iStar id = decide (suff.length = iStar.val) := by
  unfold gpvIsTargetKey
  have hlen_c : hC.length = pref.length + 1 + suff.length := by simp [heq]; omega
  by_cases hlt : iStar.val < hC.length
  · rw [dite_eq_left hlt]
    have h1 : (hC.reverse[iStar.val]'(by simpa using hlt)).1 =
        (hC.map Prod.fst).reverse[iStar.val]'(by simp [hlt]) := by simp [← List.map_reverse]
    have h2 : (hC.map Prod.fst).reverse[suff.length]'(by simp [hlen_c]) = id := by
      simp [← List.map_reverse, heq]
    rw [h1, ← h2, decide_eq_decide, (List.nodup_reverse.mpr hnd).getElem_inj_iff, eq_comm]
  · rw [dite_eq_right hlt]
    simp [show suff.length ≠ iStar.val by omega]

private theorem gpvLookup_none_not_mem_fst {β : Type} {l : List (ID × β)} {id : ID}
    (hlk : l.lookup id = none) : id ∉ l.map Prod.fst := fun hm =>
  let ⟨p, hp, he⟩ := List.mem_map.mp hm
  bne_iff_ne.mp (List.lookup_eq_none_iff.mp hlk p hp) he.symm

private def GPVSimInv1 (st : GPVIBEState n m w ID × Bool) : Prop :=
  (st.1.hCache.map Prod.fst).Nodup ∧
  ∀ id, (st.1.kCache.lookup id).isSome = true → (st.1.hCache.lookup id).isSome = true

private theorem GPVSimInv1.lookup_kCache_none {st : GPVIBEState n m w ID × Bool}
    (hst : GPVSimInv1 st) {id : ID} (hlk : st.1.hCache.lookup id = none) :
    st.1.kCache.lookup id = none := by
  cases hkl : st.1.kCache.lookup id
  · rfl
  · exact absurd (hst.2 id (by simp [hkl])) (by simp [hlk])

private noncomputable def gpvSlotLazyHandler (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (uSlot : Fin n → ZMod (2 ^ w)) (t : ID → ℕ → Bool)
    (isCachedTarget : List (ID × (Fin n → ZMod (2 ^ w))) → ID → Bool) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inl id => fun (⟨hC, kC⟩, ab) =>
    match hC.lookup id with
    | some u =>
      if isCachedTarget hC id then PMF.pure (0, (⟨hC, kC⟩, true))
      else match kC.lookup id with
        | some e => PMF.pure (e, (⟨hC, kC⟩, ab))
        | none => (gpvCondPre D A u).map fun e => (e, (⟨hC, (id, e) :: kC⟩, ab))
    | none =>
      if t id hC.length then PMF.pure (0, (⟨(id, uSlot) :: hC, kC⟩, true))
      else (gpvSyndromeDist D A).bind fun u =>
        match kC.lookup id with
        | some e => PMF.pure (e, (⟨(id, u) :: hC, kC⟩, ab))
        | none => (gpvCondPre D A u).map fun e => (e, (⟨(id, u) :: hC, (id, e) :: kC⟩, ab))
  | .inr id => fun (⟨hC, kC⟩, ab) =>
    match hC.lookup id with
    | some u => PMF.pure (u, (⟨hC, kC⟩, ab))
    | none =>
      if t id hC.length then PMF.pure (uSlot, (⟨(id, uSlot) :: hC, kC⟩, ab))
      else (gpvSyndromeDist D A).map fun u => (u, (⟨(id, u) :: hC, kC⟩, ab))

private noncomputable def gpvSlotSimHandler (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (uSlot : Fin n → ZMod (2 ^ w)) (t : ID → ℕ → Bool) :
    (q : ID ⊕ ID) → StateT (GPVIBESimCache n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inr id => fun (c, ab) =>
    match c.lookup id with
    | some (u, _) => PMF.pure (u, (c, ab))
    | none =>
      if t id c.length then PMF.pure (uSlot, ((id, (uSlot, none)) :: c, ab))
      else D.map fun e => (gpvSyndromeOf A e, ((id, (gpvSyndromeOf A e, some e)) :: c, ab))
  | .inl id => fun (c, ab) =>
    match c.lookup id with
    | some (_, some e) => PMF.pure (e, (c, ab))
    | some (_, none) => PMF.pure (0, (c, true))
    | none =>
      if t id c.length then PMF.pure (0, ((id, (uSlot, none)) :: c, true))
      else D.map fun e => (e, ((id, (gpvSyndromeOf A e, some e)) :: c, ab))

private theorem gpvSlotLazy_inv_preserve (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (t : ID → ℕ → Bool) (isCachedTarget : List (ID × (Fin n → ZMod (2 ^ w))) → ID → Bool)
    (q : ID ⊕ ID) (st : GPVIBEState n m w ID × Bool)
    (a : GPVIBEOracleSpec n m w ID q) (st' : GPVIBEState n m w ID × Bool)
    (hm : (a, st') ∈ (gpvSlotLazyHandler D A uSlot t isCachedTarget q st).support) :
    (GPVSimInv1 st → GPVSimInv1 st') ∧ st'.1.hCache.length ≤ st.1.hCache.length + 1 ∧
    ∀ x, (st.1.hCache.lookup x).isSome = true → (st'.1.hCache.lookup x).isSome = true := by
  rcases st with ⟨⟨hC, kC⟩, ab⟩
  have hmono {k u x} (hx : (hC.lookup x).isSome = true) :
      (((k, u) :: hC).lookup x).isSome = true := by
    rw [List.lookup_cons_eq_ite]
    split_ifs <;> simp [hx]
  have hcons {k u ab'} (hlk : hC.lookup k = none) (hst : GPVSimInv1 (⟨hC, kC⟩, ab)) :
      GPVSimInv1 (⟨(k, u) :: hC, kC⟩, ab') :=
    ⟨List.nodup_cons.mpr ⟨gpvLookup_none_not_mem_fst hlk, hst.1⟩, fun _ hx => hmono (hst.2 _ hx)⟩
  have haddK {h' : List (ID × (Fin n → ZMod (2 ^ w)))} {k e ab'}
      (h1 : GPVSimInv1 (⟨h', kC⟩, ab')) (hmem : (h'.lookup k).isSome = true) :
      GPVSimInv1 (⟨h', (k, e) :: kC⟩, ab') :=
    ⟨h1.1, fun x hx => by
      rw [List.lookup_cons_eq_ite] at hx
      split_ifs at hx with h <;> [exact h ▸ hmem; exact h1.2 x hx]⟩
  rcases q with id | id <;> cases hlk : hC.lookup id <;> simp only [gpvSlotLazyHandler, hlk] at hm
  · split_ifs at hm
    · supp_cases hm; exact ⟨hcons hlk, le_rfl, fun _ => hmono⟩
    · supp_cases hm with ⟨u, -, hk⟩
      cases hkl : kC.lookup id <;> rw [hkl] at hk <;> supp_cases hk <;>
        exact ⟨fun hst => by
          first | exact haddK (hcons hlk hst) (by simp) | exact hcons hlk hst,
          le_rfl, fun _ => hmono⟩
  · split_ifs at hm
    · supp_cases hm; exact ⟨_root_.id, Nat.le_succ _, fun _ h => h⟩
    · cases hkl : kC.lookup id <;> rw [hkl] at hm <;> supp_cases hm <;>
        exact ⟨fun hst => by first | exact haddK hst (by simp [hlk]) | exact hst,
          Nat.le_succ _, fun _ h => h⟩
  · split_ifs at hm <;> supp_cases hm <;> exact ⟨hcons hlk, le_rfl, fun _ => hmono⟩
  · supp_cases hm; exact ⟨_root_.id, Nat.le_succ _, fun _ h => h⟩

private theorem gpvExpandSimCache_props_none (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kC : List (ID × (Fin m → ℤ))) (t : ID → ℕ → Bool)
    {hC : List (ID × (Fin n → ZMod (2 ^ w)))} {id : ID} (hlk : hC.lookup id = none)
    {c' : GPVIBESimCache n m w ID} (hc' : c' ∈ (gpvExpandSimCache D A kC t hC).support) :
    c'.lookup id = none ∧ c'.length = hC.length :=
  let ⟨_, hlen, hlc⟩ := gpvExpandSimCache_props D A kC t hC hc'
  ⟨Option.map_eq_none_iff.mp (by rw [hlc id, hlk]), hlen⟩

private theorem gpvSlotLazy_sim_step (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (t : ID → ℕ → Bool) (isCachedTarget : List (ID × (Fin n → ZMod (2 ^ w))) → ID → Bool)
    (q : ID ⊕ ID) {hC : List (ID × (Fin n → ZMod (2 ^ w)))} {kC : List (ID × (Fin m → ℤ))}
    {ab : Bool} (hst : GPVSimInv1 (⟨hC, kC⟩, ab))
    (hct : ∀ pref id u suff, hC = pref ++ (id, u) :: suff →
      isCachedTarget hC id = t id suff.length) :
    (gpvSlotLazyHandler D A uSlot t isCachedTarget q (⟨hC, kC⟩, ab)).bind
        (fun (a, (⟨h', k'⟩, ab')) => ((gpvExpandSimCache D A k' t h').map (·, ab')).map (a, ·)) =
      ((gpvExpandSimCache D A kC t hC).map (·, ab)).bind (gpvSlotSimHandler D A uSlot t q) := by
  have hjoint {α : Type} (id : ID) (proj : (Fin n → ZMod (2 ^ w)) × (Fin m → ℤ) → α) :
      (gpvSyndromeDist D A).bind (fun u => (gpvCondPre D A u).bind fun e =>
          (gpvExpandSimCache D A kC t hC).map
            fun c' => (proj (u, e), ((id, (u, some e)) :: c', ab))) =
        (gpvExpandSimCache D A kC t hC).bind fun c' => D.map fun e =>
          (proj (gpvSyndromeOf A e, e), ((id, (gpvSyndromeOf A e, some e)) :: c', ab)) := by
    simp only [PMF.map, Function.comp_def]
    pmf_swap with c'
    have hcond : (gpvSyndromeDist D A).bind (fun u => (gpvCondPre D A u).map (u, ·)) =
        gpvJointDist D A := PMF.bind_conditionalSnd (gpvJointDist D A)
    simpa [gpvJointDist, pmf_norm, PMF.map] using
      congrArg (PMF.map fun pe => (proj pe, ((id, (pe.1, some pe.2)) :: c', ab))) hcond
  rcases q with id | id <;> cases hlk : hC.lookup id with
  | none =>
    simp only [gpvSlotLazyHandler, hlk, pmf_norm]
    cases ht : t id hC.length
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, hst.lookup_kCache_none hlk, gpvExpandSimCache,
        gpvEntryOpt, pmf_norm]
      first
      | (simp only [List.lookup_cons, beq_self_eq_true, gpvExpandSimCache_cons_kCache_not_mem D A
           kC _ (gpvLookup_none_not_mem_fst hlk), pmf_norm]
         rw [hjoint id Prod.snd])
      | rw [hjoint id Prod.fst]
      exact PMF.bind_congr_on_support _ _ _ fun c' hc' => by
        simp [gpvSlotSimHandler, gpvExpandSimCache_props_none D A kC t hlk hc', ht]
    · simp only [ht, ↓reduceIte, gpvExpandSimCache, gpvEntryOpt, pmf_norm, PMF.map]
      exact PMF.bind_congr_on_support _ _ _ fun c' hc' => by
        simp [gpvSlotSimHandler, gpvExpandSimCache_props_none D A kC t hlk hc', ht]
  | some u =>
    first
    | exact by
        simp only [gpvSlotLazyHandler, hlk, gpvSlotSimHandler, pmf_norm, PMF.map]
        exact PMF.bind_congr_on_support _ _ _ fun c' hc' => by
          have hlc := (gpvExpandSimCache_props D A kC t hC hc').2.2 id
          cases hc_lk : c'.lookup id <;> simp_all
    | simp only [gpvSlotLazyHandler, hlk, pmf_norm]
      cases htar : isCachedTarget hC id
      · have hnotT : ∀ pref suff, hC = pref ++ (id, u) :: suff → t id suff.length = false :=
          fun pref suff hEq => by simpa [← hct pref id u suff hEq] using htar
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hkl : kC.lookup id with
        | some e =>
          simp only [pmf_norm, PMF.map]
          exact PMF.bind_congr_on_support _ _ _ fun c' hc' =>
            let ⟨_, _, hEq, _, hf⟩ := gpvExpandSimCache_lookup_spec D A kC t hlk hc'
            let ⟨_, he', hE⟩ := hf (hnotT _ _ hEq); by simp [gpvSlotSimHandler, he', hE e hkl]
        | none =>
          have hp := congrArg (PMF.map fun (e, c') => (e, (c', ab)))
            (gpvExpandSimCache_extract_pullout D A kC t hst.1 hlk hkl hnotT)
          simp only [pmf_norm] at hp ⊢
          rw [hp, PMF.map]
          exact PMF.bind_congr_on_support _ _ _ fun c' hc' =>
            let ⟨_, _, hEq, _, hf⟩ := gpvExpandSimCache_lookup_spec D A kC t hlk hc'
            let ⟨_, he', _⟩ := hf (hnotT _ _ hEq); by simp [gpvSlotSimHandler, he']
      · simp only [↓reduceIte, pmf_norm, PMF.map]
        exact PMF.bind_congr_on_support _ _ _ fun c' hc' =>
          let ⟨_, _, hEq, ht_c, _⟩ := gpvExpandSimCache_lookup_spec D A kC t hlk hc'
          by simp [gpvSlotSimHandler, ht_c (by rwa [← hct _ _ _ _ hEq])]

private theorem gpvGame4b_eq_slotLazy (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) :
    gpvGame4bHandler1 (ID := ID) (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar =
      gpvSlotLazyHandler D A uSlot (fun _ l => decide (l = iStar.val))
        (fun hC id => gpvIsTargetKey hC iStar id) := by
  funext q ⟨⟨hC, kC⟩, ab⟩
  rcases q with id | id <;> cases hlk : hC.lookup id <;> cases hkl : kC.lookup id <;>
    simp [gpvGame4bHandler1, gpvSlotLazyHandler, hlk, hkl]

private theorem gpvGame4b_simulates_sim1 (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1))
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) (GPVIBEChallenge ID)) :
    (ProbOracleComp.runWith
        (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar) prog
        (⟨[], []⟩, false)).bind
      (fun (a, (⟨hC, kC⟩, ab)) =>
        ((gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map (·, ab)).map
          (a, ·)) =
    ProbOracleComp.runWith (gpvIBESimHandler1PMF D A uSlot iStar) prog ([], false) := by
  rw [gpvGame4b_eq_slotLazy,
    show gpvIBESimHandler1PMF (ID := ID) D A uSlot iStar =
      gpvSlotSimHandler D A uSlot (fun _ l => decide (l = iStar.val)) by
        funext q ⟨c, ab⟩
        rcases q with id | id <;> rcases hlk : c.lookup id with _ | ⟨_, _ | _⟩ <;>
          simp [gpvIBESimHandler1PMF, gpvSlotSimHandler, hlk]]
  simpa [gpvExpandSimCache] using ProbOracleComp.runWith_simulation_of_invariant
    (gpvSlotLazyHandler D A uSlot (fun _ l => decide (l = iStar.val))
      (fun hC id => gpvIsTargetKey hC iStar id))
    (gpvSlotSimHandler D A uSlot (fun _ l => decide (l = iStar.val)))
    (fun (⟨hC, kC⟩, ab) =>
      (gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map (·, ab))
    GPVSimInv1
    (fun q st hst a st' hm => (gpvSlotLazy_inv_preserve D A uSlot _ _ q st a st' hm).1 hst)
    (fun q ⟨⟨hC, kC⟩, ab⟩ hst => gpvSlotLazy_sim_step D A uSlot _ _ q hst
      fun _ _ _ _ hEq => gpvIsTargetKey_eq_suff hst.1 iStar hEq)
    prog (⟨[], []⟩, false) ⟨List.nodup_nil, fun _ h => by simp at h⟩

private def GPVSimInv2 (idStar : ID) (st : GPVIBEState n m w ID × Bool) : Prop :=
  GPVSimInv1 st ∧ (st.1.hCache.lookup idStar).isSome = true

private theorem gpvGame4a2_eq_slotLazy (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID) (q : ID ⊕ ID)
    {st : GPVIBEState n m w ID × Bool} (hst : GPVSimInv2 idStar st) :
    gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar q st =
      gpvSlotLazyHandler D A 0 (fun id _ => decide (id = idStar))
        (fun _ id => decide (id = idStar)) q st := by
  rcases st with ⟨⟨hC, kC⟩, ab⟩
  rcases q with id | id <;> cases hlk : hC.lookup id with
  | none =>
    have hid : id ≠ idStar := fun h => absurd hst.2 (by simp [← h, hlk])
    cases hkl : kC.lookup id <;>
      simp [gpvGame4aHandler2, OracleComp.withBadFlag, gpvSlotLazyHandler, hid, memoize,
        hlk, hkl, pmf_norm, PMF.map]
  | some _ =>
    by_cases hid : id = idStar
    · subst hid
      simp [gpvGame4aHandler2, OracleComp.withBadFlag, gpvSlotLazyHandler, memoize, hlk, pmf_norm]
    · cases hkl : kC.lookup id <;>
        simp [gpvGame4aHandler2, OracleComp.withBadFlag, gpvSlotLazyHandler, hid, memoize,
          hlk, hkl, pmf_norm, PMF.map]

private theorem gpvGame4a2_simulates_sim2 (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID)
    (st₀ : GPVIBEState n m w ID) (hst₀ : GPVSimInv2 idStar (st₀, false))
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool) :
    (ProbOracleComp.runWith (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar) prog
        (st₀, false)).map (fun (b, (_, ab₂)) => if ab₂ then false else b) =
      (gpvExpandSimCache D A st₀.kCache (fun id _ => decide (id = idStar)) st₀.hCache).bind
        fun c₀ =>
          (ProbOracleComp.runWith (gpvIBESimHandler2PMF D A idStar) prog (c₀, false)).map
            fun (b, (_, ab₂)) => if ab₂ then false else b := by
  let t2 : ID → ℕ → Bool := fun id _ => decide (id = idStar)
  have hsim := ProbOracleComp.runWith_simulation_of_invariant
    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
    (gpvIBESimHandler2PMF D A idStar)
    (fun (⟨hC, kC⟩, ab) => (gpvExpandSimCache D A kC t2 hC).map (·, ab))
    (GPVSimInv2 idStar)
    (fun q st hst a st' hm => by
      rw [gpvGame4a2_eq_slotLazy D A idStar q hst] at hm
      have h := gpvSlotLazy_inv_preserve D A 0 t2 (fun _ id => decide (id = idStar)) q st a st' hm
      exact ⟨h.1 hst.1, h.2.2 idStar hst.2⟩)
    (fun q ⟨⟨hC, kC⟩, ab⟩ hst => by
      rw [gpvGame4a2_eq_slotLazy D A idStar q hst,
        gpvSlotLazy_sim_step D A 0 t2 (fun _ id => decide (id = idStar)) q hst.1
          (fun _ _ _ _ _ => rfl)]
      simp only [pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
      obtain ⟨u, hlk⟩ := Option.isSome_iff_exists.mp hst.2
      obtain ⟨_, _, _, ht, _⟩ := gpvExpandSimCache_lookup_spec D A kC t2 hlk hc'
      have hstar := ht (by simp [t2])
      rcases q with id | id <;> by_cases hid : id = idStar <;>
        simp [gpvSlotSimHandler, gpvIBESimHandler2PMF, t2, hid, hstar])
    prog (st₀, false) hst₀
  simpa [t2, pmf_norm, PMF.bind_const, PMF.map] using
    congrArg (PMF.map fun x => if x.2.2 then false else x.1) hsim

private theorem gpvExpandSimCache_stage_bridge (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (idStar : ID) {hC₁ : List (ID × (Fin n → ZMod (2 ^ w)))}
    (kC₁ : List (ID × (Fin m → ℤ))) (hnd : (hC₁.map Prod.fst).Nodup)
    (hlen1 : hC₁.length ≤ q_1) (hslot : gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar) :
    (gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁).map
        (fun c₁ => match c₁.lookup idStar with
          | some _ => c₁ | none => (idStar, (uSlot, none)) :: c₁) =
      gpvExpandSimCache D A kC₁ (fun id _ => decide (id = idStar))
        (match hC₁.lookup idStar with | some _ => hC₁ | none => (idStar, uSlot) :: hC₁) := by
  rcases (gpvTargetSlot_eq_iff_isTargetKey hnd hlen1 iStar idStar).mp hslot with
    ⟨hlt, htar⟩ | ⟨hq1, hnone⟩
  · obtain ⟨hid, hlk⟩ := gpvTargetSlot_target_spec hnd hlt htar
    rw [hlk]
    refine ((PMF.map_congr_on_support _ _ id fun c₁ hc₁ => by
      have hlc := (gpvExpandSimCache_props D A kC₁ _ hC₁ hc₁).2.2 idStar
      cases hc : c₁.lookup idStar <;> simp_all).trans (PMF.map_id _)).trans
      (gpvExpandSimCache_congr D A kC₁ fun _ id _ _ hEq => by
        rw [← gpvIsTargetKey_eq_suff hnd iStar hEq, gpvIsTargetKey, dite_eq_left hlt, hid,
          decide_eq_decide, eq_comm])
  · rw [hnone]
    simp only [gpvExpandSimCache, gpvEntryOpt, decide_true, ↓reduceIte, pmf_norm]
    rw [← gpvExpandSimCache_congr D A kC₁ (t₁ := fun _ l => decide (l = iStar.val))
      (t₂ := fun id _ => decide (id = idStar)) fun pref id u suff hEq => by
        have hlt_s : suff.length < hC₁.length := by simp [hEq]; omega
        simp [show suff.length ≠ iStar.val by omega,
          show id ≠ idStar from fun h => gpvLookup_none_not_mem_fst hnone (by simp [hEq, h])]]
    exact PMF.map_congr_on_support _ _ _ fun c₁ hc₁ => by
      simp [(gpvExpandSimCache_props_none D A kC₁ _ hnone hc₁).1]

/-- Shared two-phase eager-simulator execution kernel parameterized by ciphertext sampler `mkCt`. -/
@[expose]
noncomputable def gpvIBESimPhase
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (uSlot : Fin n → ZMod (2 ^ w)) (iStar : Fin (q_1 + 1))
    (D : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID)
    (mkCt : GPVIBEChallenge ID → PMF (DualRegev.Ciphertext m w)) : PMF Bool :=
  (ProbOracleComp.runWith (gpvIBESimHandler1PMF D A uSlot iStar)
    (adv.choose A) ([], false)).bind
    fun (ch, (cache₁, ab₁)) =>
      if ab₁ || !decide (gpvTargetSlot q_1 (cache₁.map Prod.fst) ch.idStar = iStar) then
        PMF.pure false
      else
        let cache₁' := match cache₁.lookup ch.idStar with
          | some _ => cache₁
          | none => (ch.idStar, (uSlot, none)) :: cache₁
        (mkCt ch).bind fun ct =>
          (ProbOracleComp.runWith (gpvIBESimHandler2PMF D A ch.idStar)
            (adv.guess ch.state ct) (cache₁', false)).map fun (b, (_, ab₂)) =>
              if ab₂ then false else b

private noncomputable def gpvIBESimPreSlotGame (D : PMF (Fin m → ℤ)) (η q_1 : ℕ)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun uSlot =>
      (PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
        gpvIBESimPhase A uSlot iStar D adv fun ch =>
          ProbComp.eval (DualRegev.encrypt η ⟨A, uSlot⟩ (if bit then ch.m₁ else ch.m₀))

private theorem gpvIBE_preSlot_unif_eq_simGame (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq₁ : ∀ A, (adv.choose A).IsQueryBounded q_1) (bit : Bool) :
    gpvIBEGamePreSlot D η q_1 (fun _ => PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) adv bit =
      gpvIBESimPreSlotGame D η q_1 adv bit := by
  unfold gpvIBEGamePreSlot gpvIBESimPreSlotGame gpvIBESimPhase
  refine PMF.bind_congr_on_support _ _ _ fun A _ => PMF.bind_congr_on_support _ _ _ fun uSlot _ =>
    PMF.bind_congr_on_support _ _ _ fun iStar _ => ?_
  rw [← gpvGame4b_simulates_sim1 D A uSlot iStar (adv.choose A), PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨idStar, m₀, m₁, st⟩, ⟨hC₁, kC₁⟩, ab₁⟩ hm => ?_
  simp only [pmf_norm]
  refine Eq.trans ?_ (PMF.bind_congr_on_support _ _ _ fun c₁ hc₁ => by
    rw [(gpvExpandSimCache_props D A kC₁ _ hC₁ hc₁).1]).symm
  by_cases hab : (ab₁ || !decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)) = true
  · simp [hab, PMF.bind_const]
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    rw [gpvGame4b_eq_slotLazy] at hm
    let hL := gpvSlotLazyHandler (ID := ID) D A uSlot (fun _ l => decide (l = iStar.val))
      (fun hC id => gpvIsTargetKey hC iStar id)
    have hinv1 := ProbOracleComp.runWith_invariant hL GPVSimInv1
      (fun q st hst a st' hs => (gpvSlotLazy_inv_preserve D A uSlot _ _ q st a st' hs).1 hst)
      (adv.choose A) (⟨[], []⟩, false) ⟨List.nodup_nil, fun _ h => by simp at h⟩ _ _ hm
    have hlen1 : hC₁.length ≤ q_1 := by
      simpa using ProbOracleComp.IsCostBounded.measure_runWith_le (hq₁ A) hL (·.1.hCache.length)
        (fun q st a st' hs => (gpvSlotLazy_inv_preserve D A uSlot _ _ q st a st' hs).2.1) hm
    have hinv2 : GPVSimInv2 idStar
        (⟨match hC₁.lookup idStar with | some _ => hC₁ | none => (idStar, uSlot) :: hC₁,
          kC₁⟩, false) := by
      cases hlk : hC₁.lookup idStar
      · exact ⟨⟨List.nodup_cons.mpr ⟨gpvLookup_none_not_mem_fst hlk, hinv1.1⟩, fun x hx => by
          rw [List.lookup_cons_eq_ite]
          split_ifs <;> simp [hinv1.2 x hx]⟩, by simp⟩
      · exact ⟨hinv1, by simp [hlk]⟩
    refine (PMF.bind_congr_on_support _ _ _ fun ct _ =>
      gpvGame4a2_simulates_sim2 D A idStar _ hinv2 (adv.guess st ct)).trans ?_
    rw [PMF.bind_comm,
      ← gpvExpandSimCache_stage_bridge D A uSlot iStar idStar kC₁ hinv1.1 hlen1 (by simp_all),
      PMF.bind_map]
    rfl

end EagerSim

/-! ### Direct `(m + 1)`-Sample Decision-LWE Reduction -/

section LWEReduction

variable {n m w : ℕ} {ID : Type} [DecidableEq ID]

/-- Direct trapdoor-free `(m + 1)`-sample Decision-LWE distinguisher reducing adaptive ROM
IND-ID-CPA of `gpvIBE` with uniform target digests to `(m + 1)`-sample Decision LWE. Given
challenge matrix `M ∈ ℤ_{2^w}^{(m + 1) × (n + 1)}`, columns `1..n` supply `(uSlot; A)` and
column `0` shifted at entry `0` by `msg * 2 ^ (w - 1)` for a hidden `bit` supplies the Dual-Regev
challenge ciphertext, returning `guess ^^ bit`. -/
@[expose]
noncomputable def gpvIBELWEAdv (q_1 : ℕ) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID)
    (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) : PMF Bool :=
  let A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) := fun i j => M i.succ j.succ
  let uSlot : Fin n → ZMod (2 ^ w) := fun j => M 0 j.succ
  (PMF.uniformOfFintype Bool).bind fun bit =>
    ((PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
      gpvIBESimPhase A uSlot iStar D adv fun ch =>
        PMF.pure ⟨fun i => M i.succ 0, M 0 0 + LWE.encodeBit w (if bit then ch.m₁ else ch.m₀)⟩).map
      (· ^^ bit)

/-- Concrete `(m + 1)`-sample Decision-LWE distinguishing advantage of `gpvIBELWEAdv` for
noise parameter `η` and preimage distribution `D`. -/
@[expose]
noncomputable def gpvIBELWEProb (η q_1 : ℕ) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) : ℝ≥0 :=
  Game.advantage
    ((LWE.publicMatrixLaw n (m + 1) (LWE.noiseLaw w η)).bind (gpvIBELWEAdv q_1 D adv))
    ((PMF.uniformOfFintype (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))).bind
      (gpvIBELWEAdv q_1 D adv))

private noncomputable def gpvIBEIdealCipherGame (q_1 : ℕ) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) : Game :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun uSlot =>
      (PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
        gpvIBESimPhase A uSlot iStar D adv fun _ =>
          PMF.uniformOfFintype (DualRegev.Ciphertext m w)

private theorem gpvIBE_realLWE_eq_xor (η q_1 : ℕ) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) :
    (LWE.publicMatrixLaw n (m + 1) (LWE.noiseLaw w η)).bind (gpvIBELWEAdv q_1 D adv) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (gpvIBESimPreSlotGame D η q_1 adv bit).map (· ^^ bit) := by
  simp only [gpvIBELWEAdv, gpvIBESimPreSlotGame, gpvIBESimPhase, LWE.publicMatrixLaw,
    DualRegev.encrypt, DualRegev.encryptWithCoins, LWE.eval_sampleVector, pmf_norm]
  rw [PMF.pi_fin_succ m (LWE.noiseLaw w η), ← LWE.eval_errorVector_mod m w η]
  simp only [LWE.noiseLaw, LWE.publicMatrix, Fin.cons_zero, Fin.cons_succ, pmf_norm]
  simp_rw [← DualRegev.uniform_split_publicKey_bind]
  pmf_swap with bit B iStar out
  rcases out with ⟨⟨idS, m₀, m₁, st⟩, hC, ab⟩
  by_cases hcond : (ab || !decide (gpvTargetSlot q_1 (hC.map Prod.fst) idS = iStar)) = true
  · simp [hcond, PMF.bind_const]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
    pmf_swap with s x x₀
    rfl

private theorem gpvIBE_unifLWE_eq_xor (q_1 : ℕ) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) :
    (PMF.uniformOfFintype (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))).bind
        (gpvIBELWEAdv q_1 D adv) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (gpvIBEIdealCipherGame q_1 D adv).map (· ^^ bit) := by
  rw [← DualRegev.uniform_split_lweMatrix_pair]
  simp only [gpvIBELWEAdv, gpvIBEIdealCipherGame, gpvIBESimPhase, _root_.Matrix.of_apply,
    Fin.cons_zero, Fin.cons_succ, pmf_norm]
  pmf_swap with bit A uSlot iStar out
  rcases out with ⟨⟨idS, m₀, m₁, st⟩, hC, ab⟩
  by_cases hcond : (ab || !decide (gpvTargetSlot q_1 (hC.map Prod.fst) idS = iStar)) = true
  · simp [hcond, PMF.bind_const]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    let pad := LWE.encodeBit w (if bit then m₁ else m₀)
    relabel_uniform (Equiv.mk
      (fun c : DualRegev.Ciphertext m w => (⟨c.vector, c.scalar + pad⟩ : DualRegev.Ciphertext m w))
      (fun c => ⟨c.vector, c.scalar - pad⟩)
      (fun _ => by ext <;> simp) (fun _ => by ext <;> simp))

/-- Exact `(m + 1)`-sample Decision-LWE reduction bound for `gpvIBEGamePreSlot` with uniform
target-slot digests (`GamePreSlot Unif`). -/
theorem gpvIBE_preSlot_unif_to_lwe_le {q_1 : ℕ} (η : ℕ) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq₁ : ∀ A, (adv.choose A).IsQueryBounded q_1) :
    Game.advantage
        (gpvIBEGamePreSlot D η q_1 (fun _ => PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          adv false)
        (gpvIBEGamePreSlot D η q_1 (fun _ => PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          adv true) ≤
      2 * gpvIBELWEProb η q_1 D adv := by
  simp only [gpvIBE_preSlot_unif_eq_simGame D adv hq₁, gpvIBELWEProb]
  simpa [gpvIBE_realLWE_eq_xor, gpvIBE_unifLWE_eq_xor, Game.advantage_self, add_zero] using
    Game.advantage_le_two_mul_uniform_bool_xor
      (gpvIBESimPreSlotGame D η q_1 adv) (fun _ => gpvIBEIdealCipherGame q_1 D adv)

end LWEReduction

end Cslib.Crypto.GPVIBE
