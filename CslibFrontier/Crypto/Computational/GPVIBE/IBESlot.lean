/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GPVIBE.IBESim
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# GPV '08 IBE Active-Abort and Target-Slot Pre-Sampling Hops (Games 4 → 4a → PreSlot)

This module proves the exact game equivalences transforming the target-slot guessing game
`gpvIBEGame4` into the pre-sampled target-slot game `gpvIBEGamePreSlot` for the Dual-Regev IBE
reduction ([GentryPeikertVaikuntanathan2008]):

1. `gpvIBE_game4_eq_game4a`: replaces passive tracking of target-identity extraction with active
   abort (`gpvGame4aHandler2`).
2. `gpvIBE_game4a_eq_preSlot`: pre-samples the target-slot digest `uSlot` up front and plugs it
   into slot `iStar` via `gpvGame4bHandler1`.

Concrete `gpvMPTrapdoorIdeal` instantiation (#13801 item 2) and source-checked
`CslibFrontierResults/` registration (#13801 item 3) are deferred in #13801 alongside #6861,
#1213, and #640.
(Bibliographic metadata only was checked; the full source PDF for the IBE construction was not
inspected locally.)

## Main definitions

* `Cslib.Crypto.GPVIBE.gpvGame4aHandler2`, `Cslib.Crypto.GPVIBE.gpvGame4bHandler1`: active-abort
  and target-slot pre-sampling oracle handlers.
* `Cslib.Crypto.GPVIBE.gpvIBEGame4a`, `Cslib.Crypto.GPVIBE.gpvIBEGamePreSlot`: active-abort and
  pre-sampled target-slot games.

## Main results

* `Cslib.Crypto.GPVIBE.gpvTargetSlot_target_spec`: cache lookup spec for an active target slot.
* `Cslib.Crypto.GPVIBE.gpvIBE_game4_eq_game4a`: exact equality between `gpvIBEGame4` and
  `gpvIBEGame4a`.
* `Cslib.Crypto.GPVIBE.gpvIBE_game4a_eq_preSlot`: exact equality between `gpvIBEGame4a` and
  `gpvIBEGamePreSlot`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008]
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVSignature
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Identical-Until-Bad Simulation Helper -/

section AbortMask

private theorem gpvRunWith_bind_eq_of_identicalUntilBad {ι σ α β : Type} {spec : ι → Type}
    {h₁ h₂ : (q : ι) → StateT (σ × Bool) PMF (spec q)}
    (hid : ProbOracleComp.IdenticalUntilBad h₁ h₂ OracleComp.FlagBad)
    (prog : ProbOracleComp spec α) (s : σ) (post : α × (σ × Bool) → PMF β)
    (c : PMF β) (hc : ∀ a s', post (a, (s', true)) = c) :
    (ProbOracleComp.runWith h₁ prog (s, false)).bind post =
      (ProbOracleComp.runWith h₂ prog (s, false)).bind post := by
  classical
  ext y
  have hsplit (μ : PMF (α × (σ × Bool))) : (μ.bind post) y =
      (∑' p : α × (σ × Bool), if p.2.2 then 0 else μ p * post p y) +
      μ.toOuterMeasure {x | OracleComp.FlagBad x.2} * c y := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right, ← tsum_add]
    exact tsum_congr fun ⟨a, s', b'⟩ => by cases b' <;> simp [OracleComp.FlagBad, hc]
  rw [hsplit, hsplit, hid.bad_eq prog (s, false)]
  congr 1
  exact tsum_congr fun ⟨a, s', b'⟩ => by
    cases b' <;> simp [hid.run_apply prog (s, false) a (s', false) (by simp [OracleComp.FlagBad])]

end AbortMask

/-! ### Active-Abort and Target-Slot Pre-Sampling Games -/

section Hops4PreSlot

variable {n m w η q_1 : ℕ} {ID : Type} [DecidableEq ID]

private noncomputable def gpvGame4PassiveStep (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (abFn : List (ID × (Fin n → ZMod (2 ^ w))) → ID → Bool) :
    (q : ID ⊕ ID) → GPVIBEState n m w ID →
      PMF (GPVIBEOracleSpec n m w ID q × (GPVIBEState n m w ID × Bool))
  | .inl id => fun ⟨hCache, kCache⟩ =>
    (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
      match kCache.lookup id with
      | some e => PMF.pure (e, (⟨hCache', kCache⟩, abFn hCache' id))
      | none => (kSampler u).map fun e => (e, (⟨hCache', (id, e) :: kCache⟩, abFn hCache' id))
  | .inr id => fun ⟨hCache, kCache⟩ =>
    (memoize (fun _ => hDist) id hCache).map fun (u, hCache') =>
      (u, (⟨hCache', kCache⟩, false))

private noncomputable def gpvGame4PassiveHandler (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (abFn : List (ID × (Fin n → ZMod (2 ^ w))) → ID → Bool) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q) :=
  OracleComp.withBadFlag (gpvGame4PassiveStep hDist kSampler abFn)

private noncomputable abbrev gpvGame4PassiveHandler1
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1)) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q) :=
  gpvGame4PassiveHandler hDist kSampler (fun hCache' id => gpvIsTargetKey hCache' iStar id)

private noncomputable def gpvGame4aHandler1
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1)) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q) :=
  OracleComp.withBadFlag fun
    | .inl id => fun ⟨hCache, kCache⟩ =>
      (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
        if gpvIsTargetKey hCache' iStar id then
          PMF.pure (0, (⟨hCache', kCache⟩, true))
        else
          match kCache.lookup id with
          | some e => PMF.pure (e, (⟨hCache', kCache⟩, false))
          | none => (kSampler u).map fun e => (e, (⟨hCache', (id, e) :: kCache⟩, false))
    | .inr id => fun ⟨hCache, kCache⟩ =>
      (memoize (fun _ => hDist) id hCache).map fun (u, hCache') =>
        (u, (⟨hCache', kCache⟩, false))

private noncomputable abbrev gpvGame4PassiveHandler2
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q) :=
  gpvGame4PassiveHandler hDist kSampler (fun _ id => decide (id = idStar))

/-- Active-abort stage-2 handler for Game 4a / PreSlot. -/
@[expose] noncomputable def gpvGame4aHandler2
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q) :=
  OracleComp.withBadFlag fun
    | .inl id => fun ⟨hCache, kCache⟩ =>
      if id = idStar then
        PMF.pure (0, (⟨hCache, kCache⟩, true))
      else
        (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
          match kCache.lookup id with
          | some e => PMF.pure (e, (⟨hCache', kCache⟩, false))
          | none => (kSampler u).map fun e => (e, (⟨hCache', (id, e) :: kCache⟩, false))
    | .inr id => fun ⟨hCache, kCache⟩ =>
      (memoize (fun _ => hDist) id hCache).map fun (u, hCache') =>
        (u, (⟨hCache', kCache⟩, false))

/-- Pre-sampled target-slot stage-1 handler plugging `uSlot` at slot `iStar`. -/
@[expose] noncomputable def gpvGame4bHandler1
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (uSlot : Fin n → ZMod (2 ^ w)) (iStar : Fin (q_1 + 1)) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inl id => fun (⟨hCache, kCache⟩, aborted) =>
    match hCache.lookup id with
    | some u =>
      if gpvIsTargetKey hCache iStar id then
        PMF.pure (0, (⟨hCache, kCache⟩, true))
      else
        match kCache.lookup id with
        | some e => PMF.pure (e, (⟨hCache, kCache⟩, aborted))
        | none => (kSampler u).map fun e => (e, (⟨hCache, (id, e) :: kCache⟩, aborted))
    | none =>
      if hCache.length = iStar.val then
        PMF.pure (0, (⟨(id, uSlot) :: hCache, kCache⟩, true))
      else
        hDist.bind fun u =>
          match kCache.lookup id with
          | some e => PMF.pure (e, (⟨(id, u) :: hCache, kCache⟩, aborted))
          | none =>
            (kSampler u).map fun e => (e, (⟨(id, u) :: hCache, (id, e) :: kCache⟩, aborted))
  | .inr id => fun (⟨hCache, kCache⟩, aborted) =>
    match hCache.lookup id with
    | some u => PMF.pure (u, (⟨hCache, kCache⟩, aborted))
    | none =>
      if hCache.length = iStar.val then
        PMF.pure (uSlot, (⟨(id, uSlot) :: hCache, kCache⟩, aborted))
      else
        hDist.map fun u => (u, (⟨(id, u) :: hCache, kCache⟩, aborted))

/-- Game 4a: active-abort version of Game 4. -/
noncomputable def gpvIBEGame4a (D : PMF (Fin m → ℤ)) (η q_1 : ℕ)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
      (ProbOracleComp.runWith (gpvGame4aHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) iStar)
        (adv.choose A) (⟨[], []⟩, false)).bind
        fun (⟨idStar, m₀, m₁, st⟩, (⟨hCache₁, kCache₁⟩, ab₁)) =>
          if ab₁ || !decide (gpvTargetSlot q_1 (hCache₁.map Prod.fst) idStar = iStar) then
            PMF.pure false
          else
            (memoize (fun _ => gpvSyndromeDist D A) idStar hCache₁).bind fun (uStar, hCache₁') =>
              (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind
                fun ct =>
                  (ProbOracleComp.runWith
                    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
                    (adv.guess st ct) (⟨hCache₁', kCache₁⟩, false)).map
                    fun (b, (_, ab₂)) => if ab₂ then false else b

/-- Pre-sampled target-slot game parameterized by the slot digest distribution `uDist`. -/
@[expose] noncomputable def gpvIBEGamePreSlot (D : PMF (Fin m → ℤ)) (η q_1 : ℕ)
    (uDist : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → PMF (Fin n → ZMod (2 ^ w)))
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (uDist A).bind fun uSlot =>
      (PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
        (ProbOracleComp.runWith
          (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar)
          (adv.choose A) (⟨[], []⟩, false)).bind
          fun (⟨idStar, m₀, m₁, st⟩, (⟨hCache₁, kCache₁⟩, ab₁)) =>
            if ab₁ || !decide (gpvTargetSlot q_1 (hCache₁.map Prod.fst) idStar = iStar) then
              PMF.pure false
            else
              let hCache₁' :=
                match hCache₁.lookup idStar with
                | some _ => hCache₁
                | none => (idStar, uSlot) :: hCache₁
              (ProbComp.eval (DualRegev.encrypt η ⟨A, uSlot⟩ (if bit then m₁ else m₀))).bind
                fun ct =>
                  (ProbOracleComp.runWith
                    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
                    (adv.guess st ct) (⟨hCache₁', kCache₁⟩, false)).map
                    fun (b, (_, ab₂)) => if ab₂ then false else b

/-- For an active target slot `iStar < hC₁.length`, `gpvIsTargetKey` identifies the slot key and
`hC₁.lookup` finds its corresponding value. -/
theorem gpvTargetSlot_target_spec {hC₁ : List (ID × (Fin n → ZMod (2 ^ w)))}
    (hnd : (hC₁.map Prod.fst).Nodup) {iStar : Fin (q_1 + 1)} {idStar : ID}
    (hlt : iStar.val < hC₁.length) (htar : gpvIsTargetKey hC₁ iStar idStar = true) :
    (hC₁.reverse[iStar.val]'(by simpa using hlt)).1 = idStar ∧
      hC₁.lookup idStar = some (hC₁.reverse[iStar.val]'(by simpa using hlt)).2 := by
  have hid : (hC₁.reverse[iStar.val]'(by simpa using hlt)).1 = idStar := by
    unfold gpvIsTargetKey at htar
    rw [dite_eq_left hlt] at htar
    exact of_decide_eq_true htar
  have hmem : (idStar, (hC₁.reverse[iStar.val]'(by simpa using hlt)).2) ∈ hC₁ :=
    hid ▸ List.mem_reverse.mp (List.getElem_mem (by simpa using hlt))
  exact ⟨hid, (List.lookup_eq_some_iff_mem hnd).mpr hmem⟩

private def GPVPassiveInv1 (iStar : Fin (q_1 + 1)) (p : GPVIBEState n m w ID × Bool) : Prop :=
  (p.1.hCache.map Prod.fst).Nodup ∧
  (∀ id, (p.1.kCache.lookup id).isSome = true → (p.1.hCache.lookup id).isSome = true) ∧
  (p.2 = true ↔
    ∃ id, gpvIsTargetKey p.1.hCache iStar id = true ∧ (p.1.kCache.lookup id).isSome = true)

private theorem gpvGame4PassiveHandler_mem (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (abFn : List (ID × (Fin n → ZMod (2 ^ w))) → ID → Bool)
    {q : ID ⊕ ID} {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    {kCache : List (ID × (Fin m → ℤ))} {ab : Bool} {a h' k' ab'}
    (hm : (a, (⟨h', k'⟩, ab')) ∈
      (gpvGame4PassiveHandler hDist kSampler abFn q (⟨hCache, kCache⟩, ab)).support) :
    ∃ (id : ID) (u : Fin n → ZMod (2 ^ w)) (isInl : Bool),
      (u, h') ∈ (memoize (fun _ => hDist) id hCache).support ∧
      (∀ x, (k'.lookup x).isSome = ((isInl && decide (id = x)) || (kCache.lookup x).isSome)) ∧
      ab' = (ab || (isInl && abFn h' id)) := by
  supp_cases hm [gpvGame4PassiveHandler, OracleComp.withBadFlag] with ⟨⟨_, _, _⟩, hm₀, -, rfl, rfl⟩
  cases q with
  | inr id =>
    supp_cases hm₀ [gpvGame4PassiveStep] with ⟨⟨u, _⟩, hms, -, hs, rfl⟩
    cases hs
    exact ⟨id, u, false, hms, fun _ => rfl, rfl⟩
  | inl id =>
    supp_cases hm₀ [gpvGame4PassiveStep] with ⟨⟨u, _⟩, hms, hkstep⟩
    cases hkl : kCache.lookup id <;> rw [hkl] at hkstep <;> supp_cases hkstep <;>
      exact ⟨id, u, true, hms, fun x => by
        by_cases hx : id = x
        · subst hx
          simp [hkl]
        · simp [List.lookup_cons_eq_ite, hx, Ne.symm hx], rfl⟩

private theorem gpvPassiveInv1_preserve (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (q : ID ⊕ ID) (p : GPVIBEState n m w ID × Bool) (hp : GPVPassiveInv1 iStar p)
    (a : GPVIBEOracleSpec n m w ID q) (p' : GPVIBEState n m w ID × Bool)
    (hm : (a, p') ∈ (gpvGame4PassiveHandler1 hDist kSampler iStar q p).support) :
    GPVPassiveInv1 iStar p' := by
  rcases p with ⟨⟨hCache, kCache⟩, ab⟩
  rcases p' with ⟨⟨h', k'⟩, ab'⟩
  obtain ⟨hnd, hsub, hiff⟩ := hp
  obtain ⟨id, u, isInl, hstep, hk_eq, rfl⟩ := gpvGame4PassiveHandler_mem hDist kSampler _ hm
  obtain ⟨hlk_id, hmono_lk, -⟩ := RandomOracle.mem_support_memoize_lookup (fun _ => hDist) id hstep
  have hg := (RandomOracle.mem_support_memoize_iff (fun _ => hDist) id hCache (u, h')).mp hstep
  dsimp only at hg
  refine ⟨RandomOracle.nodup_fst_of_mem_support_memoize (fun _ => hDist) id hnd hstep,
    fun x hx => ?_, ⟨fun hab => ?_, fun ⟨x, ht, hk⟩ => ?_⟩⟩
  · simp only [hk_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact hx.elim (fun ⟨_, h⟩ => by simp [← h, hlk_id]) fun h =>
      let ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsub x h); by simp [hmono_lk x v hv]
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at hab
    exact hab.elim (fun hab => let ⟨x, ht, hk⟩ := hiff.mp hab
      ⟨x, hg.elim (fun ⟨_, h⟩ => h ▸ ht) fun ⟨_, _, h⟩ => h ▸ gpvIsTargetKey_mono_cons _ ht,
        by simp [hk_eq, hk]⟩)
      fun ⟨his, htar⟩ => ⟨id, htar, by simp [hk_eq, his]⟩
  · simp only [hk_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk ⊢
    by_cases hxeq : x = id
    · subst hxeq
      exact hk.elim (fun ⟨his, _⟩ => .inr ⟨his, ht⟩) fun hk =>
        hg.elim (fun ⟨_, h⟩ => .inl (hiff.mpr ⟨x, h ▸ ht, hk⟩))
          fun ⟨hnone, _, _⟩ => absurd (hsub x hk) (by simp [hnone])
    · exact .inl (hiff.mpr ⟨x,
        (hg.elim (fun ⟨_, h⟩ => h ▸ rfl)
          fun ⟨_, _, h⟩ => h ▸ gpvIsTargetKey_cons_ne hxeq u iStar) ▸ ht,
        hk.resolve_left fun ⟨_, h⟩ => hxeq h.symm⟩)

private theorem gpvGame4a1_identicalUntilBad (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1)) :
    ProbOracleComp.IdenticalUntilBad
      (gpvGame4PassiveHandler1 (ID := ID) hDist kSampler iStar)
      (gpvGame4aHandler1 (ID := ID) hDist kSampler iStar) OracleComp.FlagBad := by
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q ⟨hC, kC⟩ a ⟨h', k'⟩ => ?_
  cases q with
  | inr _ => rfl
  | inl id =>
    simp only [gpvGame4PassiveStep, PMF.bind_apply]
    refine tsum_congr fun (u, h0) => congrArg (_ * ·) ?_
    by_cases htar : gpvIsTargetKey h0 iStar id = true
    · cases kC.lookup id <;> simp [htar, PMF.map_apply]
    · simp [htar]

private theorem gpvGame4a2_identicalUntilBad (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID) :
    ProbOracleComp.IdenticalUntilBad
      (gpvGame4PassiveHandler2 hDist kSampler idStar)
      (gpvGame4aHandler2 hDist kSampler idStar) OracleComp.FlagBad := by
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q ⟨hC, kC⟩ a ⟨h', k'⟩ => ?_
  rcases q with id | _
  · by_cases hid : id = idStar
    · simp only [gpvGame4PassiveStep, hid, ↓reduceIte, PMF.pure_apply, Prod.mk.injEq,
        Bool.false_eq_true, and_false, PMF.apply_eq_zero_iff]
      intro hm
      supp_cases hm with ⟨⟨_, _⟩, -, hk⟩
      cases hkl : kC.lookup idStar <;> rw [hkl] at hk <;> supp_cases hk
    · simp only [gpvGame4PassiveStep, hid, ↓reduceIte, decide_false]
      rfl
  · rfl

private theorem gpvGame4Passive_proj {α : Type} (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (abFn : List (ID × (Fin n → ZMod (2 ^ w))) → ID → Bool)
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α) (st₀ : GPVIBEState n m w ID) :
    (ProbOracleComp.runWith (gpvGame4PassiveHandler hDist kSampler abFn) prog
        (st₀, false)).map (Prod.map id Prod.fst) =
      ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₀ :=
  ProbOracleComp.runWith_withBadFlag_map_fst (gpvGame4PassiveStep hDist kSampler abFn)
    (gpvIBEHandler hDist kSampler) (fun q ⟨_, kC⟩ => by
      cases q with
      | inl id =>
        simp only [gpvGame4PassiveStep, gpvIBEHandler, PMF.map_bind]
        exact PMF.bind_congr_on_support _ _ _ fun _ _ => by cases kC.lookup id <;> simp [pmf_norm]
      | inr id => simp [gpvGame4PassiveStep, gpvIBEHandler, pmf_norm])
    prog st₀ false

private theorem gpvStage2_eq_abort (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID)
    (st₀ : GPVIBEState n m w ID) (hnot : (st₀.kCache.lookup idStar).isSome = false)
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool) :
    (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₀).map
        (fun (b, st₂) => if (st₂.kCache.lookup idStar).isSome then false else b) =
      (ProbOracleComp.runWith (gpvGame4aHandler2 hDist kSampler idStar) prog (st₀, false)).map
        (fun (b, (_, ab₂)) => if ab₂ then false else b) := by
  rw [← gpvGame4Passive_proj hDist kSampler (fun _ id => decide (id = idStar)) prog st₀,
    PMF.map_comp]
  refine (PMF.map_congr_on_support _ _ (fun (b, (_, ab₂)) => if ab₂ then false else b)
    fun ⟨b, st', ab'⟩ hm => by
      have hab : ab' = (st'.kCache.lookup idStar).isSome :=
        ProbOracleComp.runWith_invariant (gpvGame4PassiveHandler2 hDist kSampler idStar)
          (fun p => p.2 = (p.1.kCache.lookup idStar).isSome)
          (fun _ ⟨⟨_, _⟩, _⟩ heq _ ⟨⟨_, _⟩, _⟩ hs =>
            let ⟨_, _, _, _, hk, h⟩ := gpvGame4PassiveHandler_mem hDist kSampler _ hs
            by
              dsimp only at heq ⊢
              rw [h, hk idStar, heq, Bool.or_comm])
          prog (st₀, false) hnot.symm b (st', ab') hm
      simp [hab]).trans ?_
  simpa only [PMF.map, Function.comp_def] using gpvRunWith_bind_eq_of_identicalUntilBad
    (gpvGame4a2_identicalUntilBad hDist kSampler idStar) prog st₀
    (fun (b, (_, ab₂)) => PMF.pure (if ab₂ then false else b)) (PMF.pure false) fun _ _ => rfl

private theorem gpvStage2_eq_false_of_extracted (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID)
    (st₀ : GPVIBEState n m w ID) (hk₀ : (st₀.kCache.lookup idStar).isSome = true)
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool) :
    (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₀).map
        (fun (b, st₂) => if (st₂.kCache.lookup idStar).isSome then false else b) =
      PMF.pure false := by
  rw [← gpvGame4Passive_proj hDist kSampler (fun _ _ => false) prog st₀, PMF.map_comp]
  refine (PMF.map_congr_on_support _ _ (fun _ => false) fun ⟨b, st₂, ab⟩ hm => by
    have hst := ProbOracleComp.runWith_invariant _
      (fun p => (p.1.kCache.lookup idStar).isSome = true)
      (fun _ ⟨⟨_, _⟩, _⟩ hs _ ⟨⟨_, _⟩, _⟩ hst =>
        let ⟨_, _, _, _, hk, _⟩ := gpvGame4PassiveHandler_mem hDist kSampler _ hst
        by simp [hk idStar, hs])
      prog (st₀, false) hk₀ b (st₂, ab) hm
    simp only [Function.comp_def, Prod.map_apply, id_eq, hst, ↓reduceIte]).trans (PMF.map_const _ _)

private theorem gpvGame4_stage1_post_eq (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) {idStar m₀ m₁ st hC₁ kC₁ ab₁}
    (hinv : GPVPassiveInv1 iStar (⟨hC₁, kC₁⟩, ab₁)) (hlen : hC₁.length ≤ q_1) :
    ((memoize (fun _ => gpvSyndromeDist D A) idStar hC₁).bind fun (uStar, hC₁') =>
        (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
            (adv.guess st ct) ⟨hC₁', kC₁⟩).map fun (b, st₂) =>
              decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar) &&
                if (st₂.kCache.lookup idStar).isSome then false else b) =
      (if ab₁ || !decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar) then
        PMF.pure false
      else
        (memoize (fun _ => gpvSyndromeDist D A) idStar hC₁).bind fun (uStar, hC₁') =>
          (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind fun ct =>
            (ProbOracleComp.runWith
              (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
              (adv.guess st ct) (⟨hC₁', kC₁⟩, false)).map fun (b, (_, ab₂)) =>
                if ab₂ then false else b) := by
  by_cases hslot : gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar
  · obtain ⟨hnd₁, hmem₁, hiff₁⟩ := hinv
    have hts := (gpvTargetSlot_eq_iff_isTargetKey hnd₁ hlen iStar idStar).mp hslot
    cases ab₁ with
    | true =>
      obtain ⟨id₀, htar₀, hk₀⟩ := hiff₁.mp rfl
      obtain rfl : idStar = id₀ := hts.elim
        (fun ⟨hlt, htar⟩ => (gpvTargetSlot_target_spec hnd₁ hlt htar).1.symm.trans
          (gpvTargetSlot_target_spec hnd₁ hlt htar₀).1)
        (fun ⟨hq1, _⟩ => by simp [gpvIsTargetKey, show ¬(iStar.val < hC₁.length) by omega] at htar₀)
      simp only [hslot, decide_true, Bool.true_and, Bool.true_or, ↓reduceIte]
      simp_rw [fun h' ct => gpvStage2_eq_false_of_extracted (gpvSyndromeDist D A) (gpvCondPre D A)
        idStar ⟨h', kC₁⟩ hk₀ (adv.guess st ct)]
      simp [PMF.bind_const]
    | false =>
      have hk_none : (kC₁.lookup idStar).isSome = false := Bool.eq_false_iff.mpr fun hk1 =>
        hts.elim (fun ⟨_, htar⟩ => Bool.noConfusion (hiff₁.mpr ⟨idStar, htar, hk1⟩))
          (fun ⟨_, hnone⟩ => absurd (hmem₁ idStar hk1) (by simp [hnone]))
      simp only [hslot, decide_true, Bool.false_or, Bool.not_true, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte]
      simp_rw [fun h' ct => gpvStage2_eq_abort (gpvSyndromeDist D A) (gpvCondPre D A) idStar
        ⟨h', kC₁⟩ hk_none (adv.guess st ct)]
  · cases ab₁ <;> simp [hslot, PMF.map, Function.comp_def, PMF.bind_const]

/-- Exact equivalence between Game 4 and active-abort Game 4a. -/
theorem gpvIBE_game4_eq_game4a (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq₁ : ∀ A, (adv.choose A).IsQueryBounded q_1) (bit : Bool) :
    gpvIBEGame4 D η q_1 adv bit = gpvIBEGame4a D η q_1 adv bit := by
  unfold gpvIBEGame4 gpvIBEGame4a
  refine PMF.bind_congr_on_support _ _ _ fun A _ =>
    PMF.bind_congr_on_support _ _ _ fun iStar _ => ?_
  set hD := gpvSyndromeDist D A
  set kS := gpvCondPre D A
  refine Eq.trans ?_ (gpvRunWith_bind_eq_of_identicalUntilBad
    (gpvGame4a1_identicalUntilBad hD kS iStar)
    (adv.choose A) ⟨[], []⟩ _ (PMF.pure false) fun ⟨_, _, _, _⟩ ⟨_, _⟩ => by simp)
  rw [← gpvGame4Passive_proj hD kS (fun h' id => gpvIsTargetKey h' iStar id)
    (adv.choose A) ⟨[], []⟩, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨idStar, m₀, m₁, st⟩, ⟨hC₁, kC₁⟩, ab₁⟩ hm => ?_
  have hinv := ProbOracleComp.runWith_invariant (gpvGame4PassiveHandler1 hD kS iStar)
    (GPVPassiveInv1 iStar) (gpvPassiveInv1_preserve hD kS iStar) (adv.choose A) (⟨[], []⟩, false)
    ⟨List.nodup_nil, fun _ h => by simp at h, by simp [gpvIsTargetKey]⟩ _ _ hm
  have hlen : hC₁.length ≤ q_1 := by
    simpa using ProbOracleComp.IsCostBounded.measure_runWith_le (hq₁ A)
      (gpvGame4PassiveHandler1 hD kS iStar) (·.1.hCache.length)
      (fun _ ⟨⟨hC, _⟩, _⟩ _ _ hs =>
        let ⟨id, _, _, hstep, _, _⟩ := gpvGame4PassiveHandler_mem hD kS _ hs
        RandomOracle.length_le_of_mem_support_memoize _ id hC hstep) hm
  simpa only [Function.comp_def, Prod.map_apply, id_eq] using
    gpvGame4_stage1_post_eq D adv bit A iStar hinv hlen

private noncomputable def gpvSlotDist (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) (hCache : List (ID × (Fin n → ZMod (2 ^ w)))) :
    PMF (Fin n → ZMod (2 ^ w)) :=
  if h : iStar.val < hCache.length then
    PMF.pure (hCache.reverse[iStar.val]'(by simpa using h)).2
  else hDist

omit [DecidableEq ID] in
private theorem gpvSlotDist_cons_ne (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) (hC : List (ID × (Fin n → ZMod (2 ^ w))))
    (id : ID) (u : Fin n → ZMod (2 ^ w)) (hne : hC.length ≠ iStar.val) :
    gpvSlotDist hDist iStar ((id, u) :: hC) = gpvSlotDist hDist iStar hC := by
  unfold gpvSlotDist
  by_cases hlt : iStar.val < hC.length
  · have hlt' : iStar.val < ((id, u) :: hC).length := Nat.lt_succ_of_lt hlt
    rw [dite_eq_left hlt', dite_eq_left hlt]
    simp only [List.reverse_cons]
    rw [List.getElem_append_left (by simpa using hlt)]
  · rw [dite_eq_right (by simp; omega), dite_eq_right hlt]

private theorem gpvGame4aHandler1_hCache_step (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    {q : ID ⊕ ID} {st st' : GPVIBEState n m w ID × Bool} {a : GPVIBEOracleSpec n m w ID q}
    (hm : (a, st') ∈ (gpvGame4aHandler1 hDist kSampler iStar q st).support) :
    ∃ id u, (u, st'.1.hCache) ∈ (memoize (fun _ => hDist) id st.1.hCache).support := by
  rcases st with ⟨⟨hC, kC⟩, ab⟩
  rcases st' with ⟨⟨h', k'⟩, ab'⟩
  supp_cases hm [gpvGame4aHandler1, OracleComp.withBadFlag] with ⟨⟨_, _, _⟩, hm, -, rfl, rfl⟩
  rcases q with id | id
  · supp_cases hm with ⟨⟨u, _⟩, hms, hks⟩
    rcases hks with ⟨-, -, hs, -⟩ | ⟨-, hks⟩
    · cases hs; exact ⟨id, u, hms⟩
    · cases hkl : kC.lookup id <;> rw [hkl] at hks <;> supp_cases hks <;> exact ⟨id, u, hms⟩
  · supp_cases hm with ⟨⟨u, _⟩, hms, -, hs, -⟩
    cases hs; exact ⟨id, u, hms⟩

private theorem gpvGame4a_simulates_preSlot {β : Type} (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) (GPVIBEChallenge ID))
    (cont : (Fin n → ZMod (2 ^ w)) → GPVIBEChallenge ID × (GPVIBEState n m w ID × Bool) → PMF β) :
    (ProbOracleComp.runWith (gpvGame4aHandler1 hDist kSampler iStar) prog (⟨[], []⟩, false)).bind
        (fun x => (gpvSlotDist hDist iStar x.2.1.hCache).bind fun uSlot => cont uSlot x) =
      hDist.bind fun uSlot =>
        (ProbOracleComp.runWith (gpvGame4bHandler1 hDist kSampler uSlot iStar) prog
          (⟨[], []⟩, false)).bind (cont uSlot) := by
  let h4b : (q : ID ⊕ ID) → StateT ((Fin n → ZMod (2 ^ w)) × (GPVIBEState n m w ID × Bool)) PMF
      (GPVIBEOracleSpec n m w ID q) :=
    fun q (uSlot, st) => (gpvGame4bHandler1 hDist kSampler uSlot iStar q st).map
      fun (a, st') => (a, (uSlot, st'))
  have hsim := ProbOracleComp.runWith_simulation (gpvGame4aHandler1 hDist kSampler iStar) h4b
    (fun st => (gpvSlotDist hDist iStar st.1.hCache).map (·, st))
    (fun q ⟨⟨hC, kC⟩, ab⟩ => by
      simp only [pmf_norm]
      rcases q with id | id <;> cases hlk : hC.lookup id with
      | none =>
        simp only [gpvGame4aHandler1, OracleComp.withBadFlag, h4b, gpvGame4bHandler1, hlk,
          memoize_of_none _ _ _ hlk, gpvIsTargetKey_cons_self hlk _ iStar, pmf_norm]
        by_cases heq : hC.length = iStar.val
        · simp [heq, gpvSlotDist, pmf_norm]
        · cases kC.lookup id <;>
            simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte,
              gpvSlotDist_cons_ne hDist iStar hC id _ heq, pmf_norm, PMF.map,
              Prod.map_apply, id_eq, Bool.or_false] <;>
            try simp_rw [PMF.bind_comm (kSampler _) (gpvSlotDist hDist iStar hC)]
          all_goals exact PMF.bind_comm _ _ _
      | some _ =>
        simp only [gpvGame4aHandler1, OracleComp.withBadFlag, h4b, gpvGame4bHandler1, hlk,
          memoize_of_some _ _ _ _ hlk, pmf_norm, PMF.map, Prod.map_apply, id_eq, Bool.or_false]
        first
        | done
        | by_cases htar : gpvIsTargetKey hC iStar id = true
          · simp [htar, pmf_norm]
          · cases kC.lookup id <;>
              simp only [htar, Bool.false_eq_true, ↓reduceIte, pmf_norm,
                Prod.map_apply, id_eq, Bool.or_false]
            exact PMF.bind_comm _ _ _)
    prog (⟨[], []⟩, false)
  rw [show gpvSlotDist hDist iStar ([] : List _) = hDist by simp [gpvSlotDist]] at hsim
  have hsim' := hsim.trans <| by
    simp only [pmf_norm]
    exact PMF.bind_congr_on_support _ _ _ fun uSlot _ =>
      (ProbOracleComp.runWith_map_state _ h4b (fun st => (uSlot, st)) (fun _ _ => rfl) prog _).symm
  simpa only [pmf_norm] using congrArg (·.bind fun (a, uSlot, st') => cont uSlot (a, st')) hsim'

/-- Exact equivalence between active-abort Game 4a and pre-sampled `gpvIBEGamePreSlot`. -/
theorem gpvIBE_game4a_eq_preSlot (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq₁ : ∀ A, (adv.choose A).IsQueryBounded q_1) (bit : Bool) :
    gpvIBEGame4a D η q_1 adv bit = gpvIBEGamePreSlot D η q_1 (gpvSyndromeDist D) adv bit := by
  unfold gpvIBEGame4a gpvIBEGamePreSlot
  refine PMF.bind_congr_on_support _ _ _ fun A _ => ?_
  rw [PMF.bind_comm (gpvSyndromeDist D A) (PMF.uniformOfFintype (Fin (q_1 + 1)))]
  refine PMF.bind_congr_on_support _ _ _ fun iStar _ => ?_
  set hD := gpvSyndromeDist D A
  set kS := gpvCondPre D A
  rw [← gpvGame4a_simulates_preSlot hD kS iStar (adv.choose A)]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨idStar, m₀, m₁, st⟩, ⟨hC₁, kC₁⟩, ab₁⟩ hm => ?_
  by_cases hab : (ab₁ || !decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)) = true
  · simp [hab, PMF.bind_const]
  · have hnd : (hC₁.map Prod.fst).Nodup := ProbOracleComp.runWith_invariant
      (gpvGame4aHandler1 hD kS iStar) (fun st => (st.1.hCache.map Prod.fst).Nodup)
      (fun _ _ hnd _ _ hs => let ⟨id, _, hms⟩ := gpvGame4aHandler1_hCache_step hD kS iStar hs
        RandomOracle.nodup_fst_of_mem_support_memoize (fun _ => hD) id hnd hms)
      (adv.choose A) (⟨[], []⟩, false) List.nodup_nil _ _ hm
    have hlen : hC₁.length ≤ q_1 := by
      simpa using ProbOracleComp.IsCostBounded.measure_runWith_le (hq₁ A)
        (gpvGame4aHandler1 hD kS iStar) (·.1.hCache.length)
        (fun _ st _ _ hs => let ⟨id, _, hms⟩ := gpvGame4aHandler1_hCache_step hD kS iStar hs
          RandomOracle.length_le_of_mem_support_memoize _ id st.1.hCache hms) hm
    rcases (gpvTargetSlot_eq_iff_isTargetKey hnd hlen iStar idStar).mp (by simp_all) with
      ⟨hlt, htar⟩ | ⟨_, hnone⟩
    · have hlook := (gpvTargetSlot_target_spec hnd hlt htar).2
      simp [hab, gpvSlotDist, hlt, hlook, memoize_of_some _ _ _ _ hlook, pmf_norm]
    · simp [hab, gpvSlotDist, show ¬iStar.val < hC₁.length by omega, hnone,
        memoize_of_none _ _ _ hnone, pmf_norm]

end Hops4PreSlot

end Cslib.Crypto.GPVIBE
