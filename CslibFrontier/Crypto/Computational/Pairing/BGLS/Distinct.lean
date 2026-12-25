/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Pairing.BGLS
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop

/-!
# BGLS distinct-message aggregate security: fixed-group typed ROM step

This module complements `CslibFrontier.Crypto.Computational.Pairing.BGLS` by formalizing the
**fixed-group typed random-oracle model (ROM) intermediate step** for distinct-message BGLS
aggregate unforgeability without knowledge-of-secret-key (KOSK) registration (after
[BonehGentryLynnShacham2003]; [BonehShoup2023], Section 15.5.2): given a `ZMod q`-linear pairing
homomorphism `ψ : G₁ →ₗ[ZMod q] G₀` satisfying `ψ g₁ = g₀` (generalizing symmetric Type-1 pairings
`G₁ = G₀` with `ψ = LinearMap.id`), any call-bounded aggregate forger making at most `Qs` signing
queries and `Qro` random-oracle hash queries and outputting at most `N` keys on pairwise distinct
messages (`ms.Nodup`) has forging probability `Game.succProbability (distinctGame P d N A)` at most
`2.72 * (Qs + N)` times the co-CDH success probability of the explicit banked Coron co-CDH
reduction `bankedReduction`.

This module is a fixed-group typed ROM step: `bankedReduction` is certified at the word level by
`bglsDistinctBankedCoCDHAdversary` (`isPPT_bglsDistinctBankedCoCDHAdversary`) and yields the
asymptotic distinct-message EUF-CMA theorem `CoCDH.wordDistinctEufCma_bgls` in
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`.

## Main definitions

* `Cslib.Crypto.BGLS.distinctGame`: fixed-group typed ROM distinct-message BGLS aggregate EUF-CMA
  game (`ms.Nodup`, no KOSK).
* `Cslib.Crypto.BGLS.bankedLookupList`, `Cslib.Crypto.BGLS.bankedReductionFinish`,
  `Cslib.Crypto.BGLS.bankedReduction`: exposed presampled Coron co-CDH reduction for
  distinct-message BGLS aggregate forgers.

## Main results

* `Cslib.Crypto.BGLS.succProbability_aggGame_le_of_expLaw`,
  `Cslib.Crypto.BGLS.succProbability_distinctGame_le_of_banked`,
  `Cslib.Crypto.BGLS.succProbability_distinctGame_le_of_expLaw`,
  `Cslib.Crypto.BGLS.succProbability_distinctGame_le_coCdh`: shared banked Coron aggregate transfer
  and intermediate fixed-group typed ROM Coron co-CDH bounds for distinct-message BGLS (no KOSK,
  assuming `ψ : G₁ →ₗ[ZMod q] G₀` with `ψ g₁ = g₀`).

## References

* [D. Boneh, C. Gentry, B. Lynn, H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003][BonehGentryLynnShacham2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5.2 (pp. 631–633).
-/

public section

namespace Cslib.Crypto.BGLS

open Cslib.Probability Cslib.OracleComp Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.PairingGroupFamily
open scoped ENNReal NNReal

section DistinctMessage

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

private abbrev FSpec :=
  ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)

private abbrev BankTable (Val : Type) := List (List Bool × (Val × ℕ))

/-- Fixed-group typed ROM distinct-message BGLS aggregate EUF-CMA game (intermediate model step
after [BonehGentryLynnShacham2003], without KOSK): accepts iff `pks.length ≤ N`, the forged
messages `ms` are pairwise distinct (`ms.Nodup`), `AggregateSignature.asigFresh` holds, and
`verify` passes under the shared lazy random oracle. -/
noncomputable def distinctGame [Fintype (P.G₀.Carrier d)] (N : ℕ) (A : Forger P d) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let pk := α • P.G₁.generator d
  let c ← A.coins
  let ⟨forged, cache, signed⟩ ←
    (interpret (handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run ([], [])
  let hs ← (interpret (oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache
  return (decide (forged.pks.length ≤ N) && decide forged.ms.Nodup &&
    AggregateSignature.asigFresh pk forged.pks forged.ms signed &&
    decide (verify (P.pair d) (P.G₁.generator d) forged.pks hs.1 forged.sig))

/-- Specification equation for `distinctGame`. -/
theorem distinctGame_eq [Fintype (P.G₀.Carrier d)] (N : ℕ) (A : Forger P d) :
    distinctGame P d N A = do
      let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let pk := α • P.G₁.generator d
      let c ← A.coins
      let ⟨forged, cache, signed⟩ ←
        (interpret (handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run ([], [])
      let hs ← (interpret (oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache
      return (decide (forged.pks.length ≤ N) && decide forged.ms.Nodup &&
        AggregateSignature.asigFresh pk forged.pks forged.ms signed &&
        decide (verify (P.pair d) (P.G₁.generator d) forged.pks hs.1 forged.sig)) := by
  rfl

/-- Sequentially look up (or allocate from `vals` with `fallback`) the banked value for each
message in `ms`, advancing the step counter by `1` per entry. -/
@[expose] def bankedLookupList {Val : Type} (fallback : Val) (vals : List Val) :
    List (List Bool) → List (List Bool × (Val × ℕ)) × ℕ → List Val
  | [], _ => []
  | m :: ms, (table, count) =>
    match table.lookup m with
    | some (val, _) => val :: bankedLookupList fallback vals ms (table, count + 1)
    | none =>
      let val := vals.getD count fallback
      val :: bankedLookupList fallback vals ms ((m, (val, count)) :: table, count + 1)

/-- Finish the banked Coron co-CDH reduction for a distinct-message BGLS aggregate forger:
if un-aborted and `out.pks.length = out.ms.length ≤ N`, look up the Coron samples `(cᵢ, ρᵢ)` of
`out.ms` and return `out.sig - ∑ᵢ (if cᵢ then ρᵢ • u₀ else ρᵢ • ψ pkᵢ)`. -/
@[expose] def bankedReductionFinish
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d) (N : ℕ)
    (u₀ : P.G₀.Carrier d) (samples : List (Bool × ZMod (P.G₀.order d)))
    (out : Forgery P d) :
    List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)) × Bool × ℕ → P.G₀.Carrier d
  | (table, aborted, count) =>
    if aborted then 0
    else if out.pks.length = out.ms.length ∧ out.ms.length ≤ N then
      let entries := bankedLookupList (false, 0) samples out.ms (table, count)
      out.sig - (List.zipWith
        (fun e pk => if e.1 then e.2 • u₀ else e.2 • ψ pk) entries out.pks).sum
    else 0

/-- Fixed-group typed ROM banked Coron co-CDH reduction for distinct-message BGLS
(exposed to match `PairingGroupFamily.blsBankedReduction`): samples `K` i.i.d. coins `cs ~ coin`
and scalars `rhos ~ expLaw` (defaulting to exact uniform on `ZMod q`), runs `A` under
`PairingGroupFamily.blsBankedReductionStep`, and extracts `(α * β) • g₀` via
`bankedReductionFinish`. Word-level strict-PPT certification and asymptotic security live in
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`. -/
@[expose] noncomputable def bankedReduction
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d) (N : ℕ)
    (A : Forger P d) (K : ℕ) (coin : PMF Bool)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (expLaw : PMF (ZMod (P.G₀.order d)) := PMF.uniformOfFintype (ZMod (P.G₀.order d))) :
    PMF (P.G₀.Carrier d) :=
  A.coins.bind fun s =>
    (PMF.iid coin K).bind fun cs =>
      (PMF.iid expLaw K).map fun rhos =>
        let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
        let res := (OracleComp.interpret (P.blsBankedReductionStep d u₀ v₀ samples)
          (A.forge u₁ s)).run ([], false, 0)
        bankedReductionFinish P d ψ N u₀ samples res.1 res.2

/-! #### Algebraic extraction using `ψ : G₁ →ₗ[ZMod q] G₀` -/

private theorem pair_psi_eq (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) (pk : P.G₁.Carrier d) :
    P.pair d (ψ pk) (P.G₁.generator d) = P.pair d (P.G₀.generator d) pk := by
  obtain ⟨x, hx⟩ := P.G₁.toFamily.smul_generator_surjective d pk
  let x' : ZMod (P.G₀.order d) := x
  have hx' : x' • P.G₁.generator d = pk := hx
  rw [← hx', map_smul, hψ, map_smul, LinearMap.smul_apply, map_smul]

private theorem pair_coronSampleElem_false
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) (α β : ZMod (P.G₀.order d))
    {e : Bool × ZMod (P.G₀.order d)} (he : e.1 = false) (pk : P.G₁.Carrier d) :
    P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) pk =
      P.pair d (if e.1 then e.2 • (α • P.G₀.generator d) else e.2 • ψ pk) (P.G₁.generator d) := by
  simp only [coronSampleElem, he, Bool.false_eq_true, ↓reduceIte,
    map_smul, LinearMap.smul_apply, pair_psi_eq P d ψ hψ pk]

private theorem pair_sub_banked_eq (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) (α β : ZMod (P.G₀.order d)) :
    ∀ (es : List (Bool × ZMod (P.G₀.order d))) (pks : List (P.G₁.Carrier d)) (idx : Option ℕ)
      (hlen : es.length = pks.length),
      (∀ j, idx = some j → ∃ hj : j < pks.length,
        pks[j] = α • P.G₁.generator d ∧ (es[j]'(by omega)).1 = true) →
      (∀ (i : ℕ) (hi : i < es.length), idx ≠ some i → es[i].1 = false) →
      (List.zipWith (fun e pk => P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) pk)
        es pks).sum - P.pair d (List.zipWith (fun e pk =>
          if e.1 then e.2 • (α • P.G₀.generator d) else e.2 • ψ pk) es pks).sum
          (P.G₁.generator d) =
        if idx.isSome then P.pair d ((α * β) • P.G₀.generator d) (P.G₁.generator d) else 0
  | [], [], none, _, _, _ => by simp
  | [], _, some j, hlen, hidx, _ => by
    obtain ⟨hj, _⟩ := hidx j rfl
    simp only [List.length_nil] at hlen
    omega
  | _ :: _, [], _, hlen, _, _ => by cases hlen
  | e :: es, pk :: pks, idx, hlen, hidx, hf => by
    by_cases h0 : idx = some 0
    · subst h0
      obtain ⟨_, hpk, ht⟩ := hidx 0 rfl
      simp only [List.getElem_cons_zero] at hpk ht
      subst hpk
      have hh : P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) (α • P.G₁.generator d) -
          P.pair d (if e.1 then e.2 • (α • P.G₀.generator d) else e.2 • ψ (α • P.G₁.generator d))
            (P.G₁.generator d) = P.pair d ((α * β) • P.G₀.generator d) (P.G₁.generator d) := by
        simp only [coronSampleElem, ht, ↓reduceIte, map_add, LinearMap.add_apply,
          map_smul, LinearMap.smul_apply, smul_add, smul_smul, mul_comm e.2 α, add_sub_cancel_right]
      have ih := pair_sub_banked_eq ψ hψ α β es pks none (by simpa using hlen)
        (fun _ h => by cases h) (fun i hi _ => hf (i + 1) (Nat.succ_lt_succ hi) (by simp))
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ih
      simp only [List.zipWith_cons_cons, List.sum_cons, map_add, LinearMap.add_apply,
        Option.isSome_some, ↓reduceIte]
      rw [add_sub_add_comm, hh, ih, add_zero]
    · have hh := pair_coronSampleElem_false P d ψ hψ α β (e := e) (hf 0 (Nat.succ_pos _) h0) pk
      have ih := pair_sub_banked_eq ψ hψ α β es pks (idx.map Nat.pred) (by simpa using hlen)
        (fun k hk => by
          cases idx with
          | none => simp at hk
          | some j =>
            cases j with
            | zero => exact absurd rfl h0
            | succ j =>
              simp only [Option.map_some, Nat.pred_succ, Option.some.injEq] at hk
              subst hk
              obtain ⟨hj, hpk, ht⟩ := hidx (j + 1) rfl
              exact ⟨by simpa using hj, by simpa using hpk, by simpa using ht⟩)
        (fun i hi hne => hf (i + 1) (Nat.succ_lt_succ hi) fun h => hne (by simp [h]))
      simp only [List.zipWith_cons_cons, List.sum_cons, map_add, LinearMap.add_apply,
        Option.isSome_map] at ih ⊢
      rw [hh, add_sub_add_left_eq_sub, ih]

/-! #### Shared banked presampling bridge reusing `PairingGroupFamily` banked helpers -/

private structure AggCoreOut (F : Type) where
  forged : F
  signed : List (List Bool)
  hashes : List (P.G₀.Carrier d)

private def aggRunCore {F : Type} (getMs : F → List (List Bool)) (N : ℕ)
    (α : ZMod (P.G₀.order d)) (prog : OracleComp (FSpec P d) F) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (AggCoreOut P d F) := do
  let ⟨forged, signed⟩ ← (OracleComp.interpret (P.blsCoreHandler d α) prog).run []
  if (getMs forged).length ≤ N then
    let hs ← hashAll P d (getMs forged)
    return ⟨forged, signed, hs⟩
  else
    return ⟨forged, signed, []⟩

private theorem isQueryBounded_aggRunCore {F : Type} (getMs : F → List (List Bool)) (N : ℕ)
    (α : ZMod (P.G₀.order d)) {prog : OracleComp (FSpec P d) F} {Qs Qro : ℕ}
    (hs : prog.IsCostBounded signingCost Qs) (hh : prog.IsCostBounded hashCost Qro) :
    (aggRunCore P d getMs N α prog).IsQueryBounded (Qs + Qro + N) := by
  refine (P.isQueryBounded_blsCoreHandler d α hs hh []).bind fun ⟨forged, signed⟩ => ?_
  dsimp only
  split_ifs with hlen
  · have hhash := IsCostBounded.mapM (cost := fun _ => 1) (n := 1) (inputs := getMs forged)
      fun m _ => IsCostBounded.query (spec := fun _ : List Bool => P.G₀.Carrier d) m
    exact (hhash.mono (by simp [hlen])).bind fun _ => IsCostBounded.pure _ 0
  · exact IsCostBounded.pure _ N

private theorem run_interpret_aggRunCore {F : Type} [Fintype (P.G₀.Carrier d)]
    (getMs : F → List (List Bool)) (N : ℕ) (α : ZMod (P.G₀.order d))
    (prog : OracleComp (FSpec P d) F)
    (admit : P.G₁.Carrier d → F → List (P.G₀.Carrier d) → List (List Bool) → Bool)
    (hadmitLen : ∀ f hs signed, admit (α • P.G₁.generator d) f hs signed = true →
      (getMs f).length ≤ N)
    (cache : List (List Bool × P.G₀.Carrier d)) :
    ((interpret (oracle (P.G₀.Carrier d)) (aggRunCore P d getMs N α prog)).run cache).map
        (fun r => admit (α • P.G₁.generator d) r.1.forged r.1.hashes r.1.signed) =
      (do
        let ⟨forged, cache', signed⟩ ←
          (interpret (handler (P.blsTypedROMScheme d) α) prog).run (cache, [])
        let hs ← (interpret (oracle (P.G₀.Carrier d)) (hashAll P d (getMs forged))).run cache'
        return admit (α • P.G₁.generator d) forged hs.1 signed) := by
  simp only [aggRunCore, StateT.run_bind, interpret_bind, pmf_norm,
    P.run_interpret_blsCoreHandler d α prog cache []]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨forged, c', s'⟩ _ => ?_
  dsimp only [Function.comp_apply]
  split_ifs with hlen
  · simp only [interp_norm, pmf_norm]
  · have hf : ∀ hs, admit (α • P.G₁.generator d) forged hs s' = false := fun hs =>
      Bool.eq_false_iff.mpr fun h => hlen (hadmitLen forged hs s' h)
    simp only [interp_norm, pmf_norm, hf, PMF.bind_const]

private theorem bankStep_hashAll_spec {Val : Type} (proj : Val → P.G₀.Carrier d) (fallback : Val)
    (vals : List Val) (ms : List (List Bool)) (st : BankTable Val × ℕ)
    (hinv : BankInv fallback vals st.1 st.2) :
    let es := bankedLookupList fallback vals ms st
    let r := (OracleComp.interpret (bankStepHandler proj fallback vals) (hashAll P d ms)).run st
    es.length = ms.length ∧ r.1 = es.map proj ∧ r.2.2 = st.2 + ms.length ∧
      BankInv fallback vals r.2.1 r.2.2 ∧
      (∀ q e, st.1.lookup q = some e → r.2.1.lookup q = some e) ∧
      (∀ (j : ℕ) (hj : j < ms.length) (hj' : j < es.length),
        ∃ slot, r.2.1.lookup ms[j] = some (es[j], slot) ∧ slot < r.2.2) := by
  induction ms generalizing st with
  | nil => exact ⟨rfl, rfl, rfl, hinv, fun _ _ h => h, fun _ hj => by simp at hj⟩
  | cons m ms ih =>
    rcases st with ⟨table, count⟩
    have hcons : (OracleComp.interpret (bankStepHandler proj fallback vals)
        (hashAll P d (m :: ms))).run (table, count) =
        let s := bankStepIndexed proj fallback vals m (table, count)
        let t := (OracleComp.interpret (bankStepHandler proj fallback vals)
          (hashAll P d ms)).run s.2
        (s.1 :: t.1, t.2) := by
      simp only [hashAll, List.mapM_cons, interp_norm]
      rfl
    dsimp only
    rw [hcons]
    dsimp only [bankedLookupList, bankStepIndexed, bankStep]
    have hmono1 := bankStepIndexed_lookup_mono proj fallback vals m (table, count)
    have hst1 := bankStepIndexed_step_inv proj fallback vals m hinv
    cases hlook : table.lookup m with
    | some e =>
      simp only [bankStepIndexed, bankStep, hlook] at hst1
      obtain ⟨hinv1, ⟨im, hmlook, _, _⟩, _⟩ := hst1
      obtain ⟨hl, hm, hc, hi, hp, hg⟩ := ih (table, count + 1) hinv1
      refine ⟨by simp [hl], by simp [hm], by rw [hc]; simp; omega, hi, hp, fun j hj hj' => ?_⟩
      cases j with
      | zero =>
        have hlt := (hinv.1 m e.1 e.2 (List.mem_of_lookup_eq_some hlook)).1
        exact ⟨e.2, hp m e hlook, by rw [hc]; omega⟩
      | succ j => exact hg j (by simpa using hj) (by simpa using hj')
    | none =>
      simp only [bankStepIndexed, bankStep, hlook] at hst1 hmono1
      obtain ⟨hinv1, ⟨im, hmlook, _, _⟩, _⟩ := hst1
      obtain ⟨hl, hm, hc, hi, hp, hg⟩ := ih ((m, (vals.getD count fallback, count)) :: table,
        count + 1) hinv1
      refine ⟨by rw [List.length_cons, List.length_cons, hl],
        by rw [List.map_cons, hm], by rw [hc]; simp; omega, hi,
        fun q e h => hp q e (hmono1 q e h), fun j hj hj' => ?_⟩
      cases j with
      | zero => exact ⟨im, hp m _ hmlook, by rw [hc]; omega⟩
      | succ j => exact hg j (by simpa using hj) (by simpa using hj')

private theorem interpret_bankStep_aggRunCore {F Val : Type} (getMs : F → List (List Bool))
    (N : ℕ) (α : ZMod (P.G₀.order d)) (proj : Val → P.G₀.Carrier d) (fallback : Val)
    (vals : List Val) (prog : OracleComp (FSpec P d) F) :
    (OracleComp.interpret (bankStepHandler proj fallback vals)
        (aggRunCore P d getMs N α prog)).run ([], 0) =
      let ⟨⟨forged, signed⟩, st⟩ := P.runBankedForge d α proj fallback vals prog [] [] 0
      if (getMs forged).length ≤ N then
        let h := (OracleComp.interpret (bankStepHandler proj fallback vals)
          (hashAll P d (getMs forged))).run st
        (⟨forged, signed, h.1⟩, h.2)
      else (⟨forged, signed, []⟩, st) := by
  simp only [aggRunCore, StateT.run_bind, interpret_bind,
    P.runBankedForge_eq_interpret_blsCoreHandler]
  change (match P.runBankedForge d α proj fallback vals prog [] [] 0 with
    | ((forged, signed), st) =>
      (OracleComp.interpret (bankStepHandler proj fallback vals)
        (if (getMs forged).length ≤ N then
          hashAll P d (getMs forged) >>= fun hs => pure (AggCoreOut.mk forged signed hs)
        else pure (AggCoreOut.mk forged signed []))).run st) = _
  rcases P.runBankedForge d α proj fallback vals prog [] [] 0 with ⟨⟨forged, signed⟩, st⟩
  by_cases h : (getMs forged).length ≤ N <;> simp only [h, ↓reduceIte, interp_norm] <;> rfl

private theorem findIdx_fresh_spec (pk : P.G₁.Carrier d) (pks : List (P.G₁.Carrier d))
    (ms signed : List (List Bool)) (hf : AggregateSignature.asigFresh pk pks ms signed = true) :
    let j := (pks.zip ms).findIdx fun p => decide (p.1 = pk ∧ p.2 ∉ signed)
    j < pks.length ∧ j < ms.length ∧ (∀ hj : j < pks.length, pks[j] = pk) ∧
      (∀ hj' : j < ms.length, ms[j] ∉ signed) := by
  rw [AggregateSignature.asigFresh_eq_true_iff] at hf
  obtain ⟨hlen, j₀, _, hj₀', hpk₀, hm₀⟩ := hf
  have hex : ∃ p ∈ pks.zip ms, decide (p.1 = pk ∧ p.2 ∉ signed) = true :=
    ⟨(pks[j₀], ms[j₀]), List.mem_iff_getElem.mpr ⟨j₀, by simp [hlen, hj₀'], by simp⟩,
      by simp [hpk₀, hm₀]⟩
  set j := (pks.zip ms).findIdx fun p => decide (p.1 = pk ∧ p.2 ∉ signed)
  have hjz : j < (pks.zip ms).length := List.findIdx_lt_length.mpr hex
  have hjpk : j < pks.length := by
    simp only [List.length_zip, hlen, min_self] at hjz
    omega
  have hp : decide ((pks.zip ms)[j].1 = pk ∧ (pks.zip ms)[j].2 ∉ signed) = true :=
    List.findIdx_getElem (w := hjz)
  simp only [List.getElem_zip, decide_eq_true_eq] at hp
  exact ⟨hjpk, by omega, fun _ => hp.1, fun _ => hp.2⟩

private theorem length_filter_ne_lt {α : Type*} [BEq α] [LawfulBEq α] (l : List α) {x : α}
    (hx : x ∈ l) : (l.filter (· != x)).length < l.length := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · split_ifs
      · exact Nat.succ_lt_succ (ih ht)
      · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private def aggRes {F Coins : Type} (getMs : F → List (List Bool)) (N K : ℕ)
    (forge : P.G₁.Carrier d → Coins → OracleComp (FSpec P d) F)
    (α : ZMod (P.G₀.order d)) (s : Coins) (hs : Fin K → P.G₀.Carrier d) :
    AggCoreOut P d F × (BankTable (P.G₀.Carrier d) × ℕ) :=
  (OracleComp.interpret (bankStepHandler id 0 (List.ofFn hs))
    (aggRunCore P d getMs N α (forge (α • P.G₁.generator d) s))).run ([], 0)

private def aggJStar {F Coins : Type} (getPks : F → List (P.G₁.Carrier d))
    (getMs : F → List (List Bool)) (N K : ℕ)
    (forge : P.G₁.Carrier d → Coins → OracleComp (FSpec P d) F)
    (α : ZMod (P.G₀.order d)) (s : Coins) (hs : Fin K → P.G₀.Carrier d) : ℕ :=
  let out := (aggRes P d getMs N K forge α s hs).1
  ((getPks out.forged).zip (getMs out.forged)).findIdx
    fun p => decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ out.signed)

private def aggAvoid {F Coins : Type} (getPks : F → List (P.G₁.Carrier d))
    (getMs : F → List (List Bool)) (N K : ℕ)
    (forge : P.G₁.Carrier d → Coins → OracleComp (FSpec P d) F)
    (α : ZMod (P.G₀.order d)) (s : Coins) (hs : Fin K → P.G₀.Carrier d) : Finset (Fin K) :=
  let ⟨out, table, _⟩ := aggRes P d getMs N K forge α s hs
  let mStar := (getMs out.forged).getD (aggJStar P d getPks getMs N K forge α s hs) []
  ((out.signed ++ (getMs out.forged).filter (· != mStar)).filterMap fun m =>
    (table.lookup m).bind fun e => if h : e.2 < K then some ⟨e.2, h⟩ else none).toFinset

private def aggIdx {F Coins : Type} (getPks : F → List (P.G₁.Carrier d))
    (getMs : F → List (List Bool)) (N K : ℕ) (hK : 0 < K)
    (forge : P.G₁.Carrier d → Coins → OracleComp (FSpec P d) F)
    (α : ZMod (P.G₀.order d)) (s : Coins) (hs : Fin K → P.G₀.Carrier d) : Fin K :=
  let ⟨out, table, _⟩ := aggRes P d getMs N K forge α s hs
  match table.lookup ((getMs out.forged).getD (aggJStar P d getPks getMs N K forge α s hs) []) with
  | some e => if h : e.2 < K then ⟨e.2, h⟩ else ⟨0, hK⟩
  | none => ⟨0, hK⟩

private noncomputable abbrev aggBankedResult {F Coins : Type} (K : ℕ)
    (forge : P.G₁.Carrier d → Coins → OracleComp (FSpec P d) F)
    (finish : ZMod (P.G₀.order d) → ZMod (P.G₀.order d) →
      List (Bool × ZMod (P.G₀.order d)) → F →
      BankTable (Bool × ZMod (P.G₀.order d)) × Bool × ℕ → P.G₀.Carrier d)
    (α β : ZMod (P.G₀.order d)) (s : Coins)
    (cs : Fin K → Bool) (rhos : Fin K → ZMod (P.G₀.order d)) : P.G₀.Carrier d :=
  let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
  let res := (OracleComp.interpret (P.blsBankedReductionStep d (α • P.G₀.generator d)
    (β • P.G₀.generator d) samples) (forge (α • P.G₁.generator d) s)).run ([], false, 0)
  finish α β samples res.1 res.2

private theorem aggGame_eq_presampled {F Coins : Type} [Fintype (P.G₀.Carrier d)]
    (getMs : F → List (List Bool)) (coins : PMF Coins)
    (forge : P.G₁.Carrier d → Coins → OracleComp (FSpec P d) F)
    {N Qs Qro : ℕ}
    (hcall : ∀ pk s, (forge pk s).IsCostBounded signingCost Qs ∧
      (forge pk s).IsCostBounded hashCost Qro)
    (admit : P.G₁.Carrier d → F → List (P.G₀.Carrier d) → List (List Bool) → Bool)
    (hadmitLen : ∀ pk f hs signed, admit pk f hs signed = true → (getMs f).length ≤ N) :
    (do
      let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let pk := α • P.G₁.generator d
      let s ← coins
      let ⟨forged, cache, signed⟩ ←
        (interpret (handler (P.blsTypedROMScheme d) α) (forge pk s)).run ([], [])
      let hs ← (interpret (oracle (P.G₀.Carrier d)) (hashAll P d (getMs forged))).run cache
      return admit pk forged hs.1 signed) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        coins.bind fun s =>
          (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) (Qs + Qro + N)).map fun hs =>
            let out := (aggRes P d getMs N (Qs + Qro + N) forge α s hs).1
            admit (α • P.G₁.generator d) out.forged out.hashes out.signed := by
  simp only [pmf_norm]
  peel_binds α s
  have hcore := run_interpret_aggRunCore P d getMs N α (forge (α • P.G₁.generator d) s) admit
    (hadmitLen (α • P.G₁.generator d)) []
  simp only [pmf_norm] at hcore
  rw [← hcore]
  simpa only [aggRes, pmf_norm, Function.comp_def] using
    congrArg (PMF.map fun r : AggCoreOut P d F =>
        admit (α • P.G₁.generator d) r.forged r.hashes r.signed)
      (run_interpret_oracle_map_fst_eq_iid_bankStep 0
        (isQueryBounded_aggRunCore P d getMs N α
          (hcall (α • P.G₁.generator d) s).1 (hcall (α • P.G₁.generator d) s).2))

/-- Shared winning-run unpacking over an arbitrary banked value space `Val`: establishes table
simulation, length/count invariants, `bankStep_hashAll_spec`, and `findIdx_fresh_spec` once for
both the marked-coin bound (`Val = G₀`) and pointwise extraction (`Val = Bool × ZMod q`). -/
private theorem agg_winning_unpack {F Coins Val : Type} {N Qs Qro K : ℕ}
    (getPks : F → List (P.G₁.Carrier d)) (getMs : F → List (List Bool))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (forge : P.G₁.Carrier d → Coins → OracleComp (FSpec P d) F)
    (hcall : ∀ pk s, (forge pk s).IsCostBounded signingCost Qs ∧
      (forge pk s).IsCostBounded hashCost Qro)
    (admit : P.G₁.Carrier d → F → List (P.G₀.Carrier d) → List (List Bool) → Bool)
    (hadmit : ∀ pk f hs signed, admit pk f hs signed = true →
      (getPks f).length = (getMs f).length ∧ (getMs f).length ≤ N ∧
      AggregateSignature.asigFresh pk (getPks f) (getMs f) signed = true)
    (α : ZMod (P.G₀.order d)) (s : Coins) (hs : Fin K → P.G₀.Carrier d)
    (hproj0 : proj fallback = 0) (hvals : vals.map proj = List.ofFn hs)
    (hwon : admit (α • P.G₁.generator d) (aggRes P d getMs N K forge α s hs).1.forged
      (aggRes P d getMs N K forge α s hs).1.hashes
      (aggRes P d getMs N K forge α s hs).1.signed = true) :
    ∃ (forged : F) (signed : List (List Bool)) (tab : BankTable Val) (cnt : ℕ)
      (hvals' : List (P.G₀.Carrier d)) (htab : BankTable Val) (hcnt j : ℕ),
      let entries := bankedLookupList fallback vals (getMs forged) (tab, cnt)
      P.runBankedForge d α proj fallback vals (forge (α • P.G₁.generator d) s) [] [] 0 =
        ((forged, signed), tab, cnt) ∧
      aggRes P d getMs N K forge α s hs =
        (⟨forged, signed, hvals'⟩, htab.map (fun e => (e.1, Prod.map proj id e.2)), hcnt) ∧
      signed.length ≤ Qs ∧ cnt ≤ Qs + Qro ∧
      (getPks forged).length = (getMs forged).length ∧ (getMs forged).length ≤ N ∧
      admit (α • P.G₁.generator d) forged hvals' signed = true ∧
      entries.length = (getMs forged).length ∧ hvals' = entries.map proj ∧
      hcnt = cnt + (getMs forged).length ∧ BankInv fallback vals htab hcnt ∧
      (∀ q e, tab.lookup q = some e → htab.lookup q = some e) ∧
      (∀ (i : ℕ) (hi : i < (getMs forged).length) (hi' : i < entries.length),
        ∃ slot, htab.lookup (getMs forged)[i] = some (entries[i], slot) ∧ slot < hcnt) ∧
      j < (getPks forged).length ∧ j < (getMs forged).length ∧
      (∀ hj : j < (getPks forged).length, (getPks forged)[j] = α • P.G₁.generator d) ∧
      (∀ hj' : j < (getMs forged).length, (getMs forged)[j] ∉ signed) ∧
      aggJStar P d getPks getMs N K forge α s hs = j ∧
      (∀ (hKpos : 0 < K) (hj : j < (getMs forged).length) (v : P.G₀.Carrier d)
        (slot : ℕ) (hsK : slot < K),
        (htab.map fun e => (e.1, Prod.map proj id e.2)).lookup (getMs forged)[j] = some (v, slot) →
        aggIdx P d getPks getMs N K hKpos forge α s hs = ⟨slot, hsK⟩) := by
  have hrel := interpret_bankStepHandler_map proj fallback vals
    (aggRunCore P d getMs N α (forge (α • P.G₁.generator d) s)) [] 0
  simp only [hproj0, hvals, List.map_nil,
    interpret_bankStep_aggRunCore P d getMs N α proj fallback vals] at hrel
  rcases hfr : P.runBankedForge d α proj fallback vals
    (forge (α • P.G₁.generator d) s) [] [] 0 with ⟨⟨forged, signed⟩, tab, cnt⟩
  have ⟨hs_le, hcnt_le, hinv0⟩ := hfr ▸ P.runBankedForge_bounds d α proj fallback vals
    (hcall (α • P.G₁.generator d) s).1 (hcall (α • P.G₁.generator d) s).2 [] [] 0 ⟨by simp, by simp⟩
  simp only [List.length_nil, Nat.zero_add] at hs_le hcnt_le
  rw [hfr] at hrel
  dsimp only at hrel
  have hms_ok : (getPks forged).length = (getMs forged).length ∧ (getMs forged).length ≤ N := by
    have hwon' := hwon
    rw [aggRes, hrel] at hwon'
    split_ifs at hwon' <;>
      exact ⟨(hadmit _ _ _ _ hwon').1, (hadmit _ _ _ _ hwon').2.1⟩
  simp only [hms_ok.2, ↓reduceIte] at hrel
  rcases hres_eq : (OracleComp.interpret (bankStepHandler proj fallback vals)
    (hashAll P d (getMs forged))).run (tab, cnt) with ⟨hvals, htab, hcnt⟩
  rw [hres_eq] at hrel
  have ⟨hent_len, hmap_h, hhcnt, hhinv, hhpres, hent_get⟩ :=
    hres_eq ▸ bankStep_hashAll_spec P d proj fallback vals (getMs forged) (tab, cnt) hinv0
  rw [aggRes, hrel] at hwon
  dsimp only at hwon
  have hjs := findIdx_fresh_spec P d (α • P.G₁.generator d) (getPks forged) (getMs forged) signed
    (hadmit _ _ _ _ hwon).2.2
  have hj_eq : aggJStar P d getPks getMs N K forge α s hs =
      ((getPks forged).zip (getMs forged)).findIdx
        fun p => decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ signed) := by
    simp [aggJStar, aggRes, hrel]
  refine ⟨forged, signed, tab, cnt, hvals, htab, hcnt, _, rfl, hrel, hs_le, hcnt_le, hms_ok.1,
    hms_ok.2, hwon, hent_len, hmap_h, hhcnt, hhinv, hhpres, hent_get, hjs.1, hjs.2.1,
    hjs.2.2.1, hjs.2.2.2, hj_eq, fun hKpos hj v slot hsK hlk => ?_⟩
  simp only [aggIdx, aggRes, hrel, hj_eq, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some, hlk, hsK, ↓reduceDIte]

private theorem distinct_marked_event {F Coins : Type} {N Qs Qro K : ℕ} (hK : Qs + Qro + N ≤ K)
    (hKpos : 0 < K) (getPks : F → List (P.G₁.Carrier d)) (getMs : F → List (List Bool))
    (forge : P.G₁.Carrier d → Coins → OracleComp (FSpec P d) F)
    (hcall : ∀ pk s, (forge pk s).IsCostBounded signingCost Qs ∧
      (forge pk s).IsCostBounded hashCost Qro)
    (admit : P.G₁.Carrier d → F → List (P.G₀.Carrier d) → List (List Bool) → Bool)
    (hadmit : ∀ pk f hs signed, admit pk f hs signed = true →
      (getPks f).length = (getMs f).length ∧ (getMs f).length ≤ N ∧
      AggregateSignature.asigFresh pk (getPks f) (getMs f) signed = true)
    (α : ZMod (P.G₀.order d)) (s : Coins) (hs : Fin K → P.G₀.Carrier d)
    (hwon : admit (α • P.G₁.generator d) (aggRes P d getMs N K forge α s hs).1.forged
      (aggRes P d getMs N K forge α s hs).1.hashes
      (aggRes P d getMs N K forge α s hs).1.signed = true) :
    aggIdx P d getPks getMs N K hKpos forge α s hs ∉
        aggAvoid P d getPks getMs N K forge α s hs ∧
      ((aggAvoid P d getPks getMs N K forge α s hs).card : ℝ) + 1 ≤ (Qs + N : ℝ) := by
  obtain ⟨forged, signed, _, _, _, htab, hcnt, j, _, hres_eq, hs_le, hcnt_le, _, hms_le, _,
    hent_len, _, hhcnt, hhinv, _, hent_get, _, hj_ms, _, hj_fresh, hj_eq, hidx⟩ :=
    agg_winning_unpack P d getPks getMs id (0 : P.G₀.Carrier d) (List.ofFn hs) forge hcall admit
      hadmit α s hs rfl (by simp) hwon
  rw [show htab.map (fun e => (e.1, Prod.map id id e.2)) = htab by simp] at hres_eq hidx
  obtain ⟨iStar, hlookStar, hiStar_lt⟩ := hent_get j hj_ms (hent_len.symm ▸ hj_ms)
  have hmStar : (getMs forged).getD j [] = (getMs forged)[j] := by simp [hj_ms]
  refine ⟨fun hmem => ?_, ?_⟩
  · simp only [aggAvoid, hres_eq, hj_eq, hmStar, List.mem_toFinset, List.mem_filterMap,
      Option.bind_eq_some_iff] at hmem
    obtain ⟨m, hm_list, em, hml, hm_eq⟩ := hmem
    split_ifs at hm_eq with hmK
    have hi : em.2 = iStar := by
      simpa only [hidx hKpos hj_ms _ iStar (by omega) hlookStar] using
        congrArg Fin.val (Option.some.inj hm_eq)
    rw [hhinv.2 m em.1 _ _ iStar (hi ▸ hml) hlookStar] at hm_list
    exact (List.mem_append.mp hm_list).elim (hj_fresh hj_ms) fun h =>
      absurd rfl (bne_iff_ne.mp (List.mem_filter.mp h).2)
  · have h1 : (aggAvoid P d getPks getMs N K forge α s hs).card ≤
        signed.length + ((getMs forged).filter (· != (getMs forged)[j])).length := by
      simp only [aggAvoid, hres_eq, hj_eq, hmStar, ← List.length_append]
      exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
    have hflt := length_filter_ne_lt (getMs forged) (List.getElem_mem hj_ms)
    exact_mod_cast (show (aggAvoid P d getPks getMs N K forge α s hs).card + 1 ≤ Qs + N by omega)

private theorem distinct_pointwise_extract {F Coins : Type} {N Qs Qro K : ℕ} (hK : Qs + Qro + N ≤ K)
    (hKpos : 0 < K) (getPks : F → List (P.G₁.Carrier d)) (getMs : F → List (List Bool))
    (forge : P.G₁.Carrier d → Coins → OracleComp (FSpec P d) F)
    (hcall : ∀ pk s, (forge pk s).IsCostBounded signingCost Qs ∧
      (forge pk s).IsCostBounded hashCost Qro)
    (admit : P.G₁.Carrier d → F → List (P.G₀.Carrier d) → List (List Bool) → Bool)
    (hadmit : ∀ pk f hs signed, admit pk f hs signed = true →
      (getPks f).length = (getMs f).length ∧ (getMs f).length ≤ N ∧
      AggregateSignature.asigFresh pk (getPks f) (getMs f) signed = true)
    (finish : ZMod (P.G₀.order d) → ZMod (P.G₀.order d) →
      List (Bool × ZMod (P.G₀.order d)) → F →
      BankTable (Bool × ZMod (P.G₀.order d)) × Bool × ℕ → P.G₀.Carrier d)
    (hextract : ∀ (α β : ZMod (P.G₀.order d)) (samples : List (Bool × ZMod (P.G₀.order d)))
      (f : F) (signed : List (List Bool)) (tab : BankTable (Bool × ZMod (P.G₀.order d)))
      (cnt j : ℕ),
      let entries := bankedLookupList (false, 0) samples (getMs f) (tab, cnt)
      let hs := entries.map (P.coronSampleElem d (β • P.G₀.generator d))
      admit (α • P.G₁.generator d) f hs signed = true →
      (hj_pk : j < (getPks f).length) → (hj_ms : j < (getMs f).length) →
      (getPks f)[j] = α • P.G₁.generator d → (getMs f)[j] ∉ signed →
      (∀ (i : ℕ) (hi : i < entries.length) (hi' : i < (getMs f).length),
        entries[i].1 = decide ((getMs f)[i] = (getMs f)[j])) →
      finish α β samples f (tab, false, cnt) = (α * β) • P.G₀.generator d)
    (α β : ZMod (P.G₀.order d)) (s : Coins)
    (cs : Fin K → Bool) (rhos : Fin K → ZMod (P.G₀.order d))
    (hwon : admit (α • P.G₁.generator d)
      (aggRes P d getMs N K forge α s
        (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i))).1.forged
      (aggRes P d getMs N K forge α s
        (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i))).1.hashes
      (aggRes P d getMs N K forge α s
        (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i))).1.signed = true)
    (hcsStar : cs (aggIdx P d getPks getMs N K hKpos forge α s
      (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i))) = true)
    (hcsR : ∀ i ∈ aggAvoid P d getPks getMs N K forge α s
      (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i)), cs i = false) :
    aggBankedResult P d K forge finish α β s cs rhos = (α * β) • P.G₀.generator d := by
  let proj := P.coronSampleElem d (β • P.G₀.generator d)
  let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
  let hs : Fin K → P.G₀.Carrier d := fun i => proj (cs i, rhos i)
  obtain ⟨forged, signed, tab, cnt, _, htab, hcnt, j, hfr, hrel, _, hcnt_le, _, hms_le, hadm,
    hent_len, hmap_h, hhcnt, hhinv, hhpres, hent_get, hj_pk, hj_ms, hj_key, hj_fresh, hj_eq,
    hidx⟩ :=
    agg_winning_unpack P d getPks getMs proj (false, 0) samples forge hcall admit hadmit α s hs
      (by simp [proj, coronSampleElem]) (by simp [samples, hs, List.map_ofFn, Function.comp_def])
      hwon
  set entries := bankedLookupList (false, 0) samples (getMs forged) (tab, cnt)
  have hmStar : (getMs forged).getD j [] = (getMs forged)[j] := by simp [hj_ms]
  have hcoin : ∀ m c ρ i, htab.lookup m = some ((c, ρ), i) →
      ∃ hi : i < K, c = cs ⟨i, hi⟩ ∧
        (htab.map fun e => (e.1, Prod.map proj id e.2)).lookup m = some (proj (c, ρ), i) :=
    fun m c ρ i hlk => by
      have ⟨hlt, hv⟩ := hhinv.1 m (c, ρ) i (List.mem_of_lookup_eq_some hlk)
      have hiK : i < K := by omega
      exact ⟨hiK, (Prod.mk.inj (hv.trans (List.getD_ofFn_of_lt _ hiK _))).1,
        (List.lookup_map_snd _ _ m).trans (by simp [hlk])⟩
  have havoid_mem : ∀ m c ρ i, m ∈ signed ++ (getMs forged).filter (· != (getMs forged)[j]) →
      htab.lookup m = some ((c, ρ), i) → c = false := fun m c ρ i hm hlk => by
    obtain ⟨hiK, hc_eq, hlm⟩ := hcoin m c ρ i hlk
    exact hc_eq.trans (hcsR ⟨i, hiK⟩ (by
      change ⟨i, hiK⟩ ∈ aggAvoid P d getPks getMs N K forge α s hs
      simp only [aggAvoid, hrel, hj_eq, hmStar, List.mem_toFinset, List.mem_filterMap]
      exact ⟨m, hm, by simp [hlm, hiK]⟩))
  have hstep := P.blsBankedReductionStep_eq_runBankedForge d α β samples
    (forge (α • P.G₁.generator d) s) [] [] 0
  rw [show P.runBankedForge d α proj (false, 0) samples (forge (α • P.G₁.generator d) s) [] [] 0 =
    ((forged, signed), tab, cnt) from hfr] at hstep
  dsimp only [aggBankedResult, samples] at hstep ⊢
  rw [hstep fun m hm c ρ i hlk => havoid_mem m c ρ i (List.mem_append_left _ hm) (hhpres m _ hlk)]
  obtain ⟨slotStar, hslookStar, _⟩ := hent_get j hj_ms (hent_len.symm ▸ hj_ms)
  obtain ⟨hsStarK, hcStar_eq, hlmStar⟩ := hcoin _ _ _ _ hslookStar
  have hj_true : (entries[j]'(hent_len.symm ▸ hj_ms)).1 = true :=
    hcStar_eq.trans (hidx hKpos hj_ms _ slotStar hsStarK hlmStar ▸ hcsStar)
  refine hextract α β samples forged signed tab cnt j (hmap_h ▸ hadm) hj_pk hj_ms (hj_key hj_pk)
    (hj_fresh hj_ms) fun i hi hi' => ?_
  obtain ⟨slot, hslook, _⟩ := hent_get i hi' hi
  by_cases heq : (getMs forged)[i] = (getMs forged)[j]
  · rw [heq] at hslook
    rw [(Prod.mk.inj (Option.some.inj (hslook.symm.trans hslookStar))).1, hj_true,
      decide_eq_true heq]
  · rw [havoid_mem _ entries[i].1 entries[i].2 _
        (List.mem_append_right _ (List.mem_filter.mpr ⟨List.getElem_mem hi', bne_iff_ne.mpr heq⟩))
        hslook, decide_eq_false heq]

/-- Shared banked Coron co-CDH transfer for any fixed-group typed aggregate game whose admissibility
predicate implies `pks.length = ms.length ≤ N` and `AggregateSignature.asigFresh` (without
requiring `ms.Nodup`), generalizing the exponent law to any `expLaw` within statistical distance
`δ` of uniform on `ZMod (P.G₀.order d)` (incurring `(Qs + Qro + N) * δ` loss inside `2.72 * a`). -/
theorem succProbability_aggGame_le_of_expLaw {F Coins : Type} [Fintype (P.G₀.Carrier d)]
    (getPks : F → List (P.G₁.Carrier d)) (getMs : F → List (List Bool))
    (coins : PMF Coins)
    (forge : P.G₁.Carrier d → Coins →
      OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)) F)
    {N Qs Qro : ℕ}
    (hcall : ∀ pk s, (forge pk s).IsCostBounded signingCost Qs ∧
      (forge pk s).IsCostBounded hashCost Qro)
    (admit : P.G₁.Carrier d → F → List (P.G₀.Carrier d) → List (List Bool) → Bool)
    (hadmit : ∀ pk f hs signed, admit pk f hs signed = true →
      (getPks f).length = (getMs f).length ∧ (getMs f).length ≤ N ∧
      AggregateSignature.asigFresh pk (getPks f) (getMs f) signed = true)
    (finish : ZMod (P.G₀.order d) → ZMod (P.G₀.order d) →
      List (Bool × ZMod (P.G₀.order d)) → F →
      List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)) × Bool × ℕ → P.G₀.Carrier d)
    (hextract : ∀ (α β : ZMod (P.G₀.order d)) (samples : List (Bool × ZMod (P.G₀.order d)))
      (f : F) (signed : List (List Bool))
      (tab : List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ))) (cnt j : ℕ),
      let entries := bankedLookupList (false, 0) samples (getMs f) (tab, cnt)
      let hs := entries.map (P.coronSampleElem d (β • P.G₀.generator d))
      admit (α • P.G₁.generator d) f hs signed = true →
      (hj_pk : j < (getPks f).length) → (hj_ms : j < (getMs f).length) →
      (getPks f)[j] = α • P.G₁.generator d → (getMs f)[j] ∉ signed →
      (∀ (i : ℕ) (hi : i < entries.length) (hi' : i < (getMs f).length),
        entries[i].1 = decide ((getMs f)[i] = (getMs f)[j])) →
      finish α β samples f (tab, false, cnt) = (α * β) • P.G₀.generator d)
    (coin : PMF Bool) {a : ℝ} (hcoin : (coin true).toReal = a⁻¹) (ha : (Qs + N : ℝ) ≤ a)
    (expLaw : PMF (ZMod (P.G₀.order d))) {δ : ℝ≥0}
    (hexp : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d))) expLaw δ) :
    (Game.succProbability (do
      let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let pk := α • P.G₁.generator d
      let s ← coins
      let ⟨forged, cache, signed⟩ ←
        (interpret (handler (P.blsTypedROMScheme d) α) (forge pk s)).run ([], [])
      let hs ← (interpret (oracle (P.G₀.Carrier d)) (hashAll P d (getMs forged))).run cache
      return admit pk forged hs.1 signed) : ℝ) ≤
      2.72 * a * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let s ← coins
        let cs ← PMF.iid coin (Qs + Qro + N)
        let rhos ← PMF.iid expLaw (Qs + Qro + N)
        let samples := List.ofFn fun i : Fin (Qs + Qro + N) => (cs i, rhos i)
        let res := (OracleComp.interpret (P.blsBankedReductionStep d (α • P.G₀.generator d)
          (β • P.G₀.generator d) samples) (forge (α • P.G₁.generator d) s)).run ([], false, 0)
        return decide (finish α β samples res.1 res.2 = (α * β) • P.G₀.generator d)) +
        ((Qs + Qro + N : ℕ) : ℝ) * (δ : ℝ)) := by
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  let g (law : PMF (ZMod (P.G₀.order d))) : PMF Bool := do
    let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
    let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
    let s ← coins
    let cs ← PMF.iid coin (Qs + Qro + N)
    let rhos ← PMF.iid law (Qs + Qro + N)
    let samples := List.ofFn fun i : Fin (Qs + Qro + N) => (cs i, rhos i)
    let res := (OracleComp.interpret (P.blsBankedReductionStep d (α • P.G₀.generator d)
      (β • P.G₀.generator d) samples) (forge (α • P.G₁.generator d) s)).run ([], false, 0)
    return decide (finish α β samples res.1 res.2 = (α * β) • P.G₀.generator d)
  have hdist : CloseTo (g (PMF.uniformOfFintype _)) (g expLaw)
      (((Qs + Qro + N : ℕ) * δ : ℝ≥0)) := by
    simp only [g, pmf_norm]
    peel_binds
    simpa only [← ENNReal.coe_natCast, ← ENNReal.coe_mul] using
      (hexp.iid (Qs + Qro + N)).bind_left _
  have hgap := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hdist))
  rw [NNReal.coe_mul, NNReal.coe_natCast] at hgap
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgap (by positivity))
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hfalse : ∀ pk f hs signed, admit pk f hs signed = false := fun pk f hs signed =>
      Bool.eq_false_iff.mpr fun h => by
        obtain ⟨hlen, hle0, hfr⟩ := hadmit pk f hs signed h
        obtain ⟨_, i, hi, _⟩ := (AggregateSignature.asigFresh_eq_true_iff _ _ _ _).mp hfr
        omega
    simp only [hfalse, pmf_norm, PMF.bind_const, Game.coe_succProbability, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
    positivity
  · have hKpos : 0 < Qs + Qro + N := by omega
    rw [aggGame_eq_presampled P d getMs coins forge hcall admit
      (fun pk f hs signed h => (hadmit pk f hs signed h).2.1)]
    simpa only [g, aggBankedResult, pmf_norm, PMF.map, Function.comp_def] using
      P.coron_banked_succProbability_le d coins coin hcoin
        (fun α s hs =>
          let out := (aggRes P d getMs N (Qs + Qro + N) forge α s hs).1
          admit (α • P.G₁.generator d) out.forged out.hashes out.signed)
        (aggIdx P d getPks getMs N (Qs + Qro + N) hKpos forge)
        (aggAvoid P d getPks getMs N (Qs + Qro + N) forge)
        (aggBankedResult P d (Qs + Qro + N) forge finish)
        (fun α s hs hwon =>
          let ⟨hnot, hcard⟩ :=
            distinct_marked_event P d le_rfl hKpos getPks getMs forge hcall admit hadmit α s hs hwon
          ⟨hnot, hcard.trans ha⟩)
        (fun α β s cs rhos hwon hcsStar hcsR =>
          distinct_pointwise_extract P d le_rfl hKpos getPks getMs forge hcall admit hadmit finish
            hextract α β s cs rhos hwon hcsStar hcsR)

private theorem distinct_hextract
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) (N : ℕ)
    (α β : ZMod (P.G₀.order d)) (samples : List (Bool × ZMod (P.G₀.order d)))
    (f : Forgery P d) (signed : List (List Bool))
    (tab : BankTable (Bool × ZMod (P.G₀.order d))) (cnt j : ℕ)
    (hadm : (decide (f.pks.length ≤ N) && decide f.ms.Nodup &&
      AggregateSignature.asigFresh (α • P.G₁.generator d) f.pks f.ms signed &&
      decide (verify (P.pair d) (P.G₁.generator d) f.pks
        ((bankedLookupList (false, 0) samples f.ms (tab, cnt)).map
          (P.coronSampleElem d (β • P.G₀.generator d))) f.sig)) = true)
    (hj_pk : j < f.pks.length) (hj_ms : j < f.ms.length)
    (hj_key : f.pks[j] = α • P.G₁.generator d) (_ : f.ms[j] ∉ signed)
    (hent : ∀ (i : ℕ) (hi : i < (bankedLookupList (false, 0) samples f.ms (tab, cnt)).length)
      (hi' : i < f.ms.length),
      (bankedLookupList (false, 0) samples f.ms (tab, cnt))[i].1 = decide (f.ms[i] = f.ms[j])) :
    bankedReductionFinish P d ψ N (α • P.G₀.generator d) samples f (tab, false, cnt) =
      (α * β) • P.G₀.generator d := by
  set entries := bankedLookupList (false, 0) samples f.ms (tab, cnt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hadm
  obtain ⟨⟨⟨hN, hnd⟩, hfr⟩, hver⟩ := hadm
  have hlen := ((AggregateSignature.asigFresh_eq_true_iff _ _ _ _).mp hfr).1
  have hent_len : entries.length = f.ms.length := by
    have := hver.1; simp only [List.length_map] at this; omega
  simp only [bankedReductionFinish, Bool.false_eq_true, ↓reduceIte, hlen, hlen ▸ hN, and_self]
  apply P.pair_right_generator_injective d
  dsimp only
  rw [map_sub, LinearMap.sub_apply, hver.2, List.zipWith_map_left]
  refine pair_sub_banked_eq P d ψ hψ α β entries f.pks (some j) (by omega)
    (fun | _, rfl => ⟨hj_pk, hj_key, by simpa using hent j (by omega) hj_ms⟩)
    fun i hi hne => ?_
  have hne' : i ≠ j := fun h => hne (by simp [h])
  have hneM : f.ms[i]'(by omega) ≠ f.ms[j] :=
    fun h => hne' ((List.Nodup.getElem_inj_iff hnd).mp h)
  simpa [hneM] using hent i hi (by omega)

private def distinctAdmissible (N : ℕ) (pk : P.G₁.Carrier d) (f : Forgery P d)
    (hs : List (P.G₀.Carrier d)) (signed : List (List Bool)) : Bool :=
  decide (f.pks.length ≤ N) && decide f.ms.Nodup &&
    AggregateSignature.asigFresh pk f.pks f.ms signed &&
    decide (verify (P.pair d) (P.G₁.generator d) f.pks hs f.sig)

private theorem distinct_admissible_unpack {N : ℕ} (pk : P.G₁.Carrier d)
    (f : Forgery P d) (hs : List (P.G₀.Carrier d)) (signed : List (List Bool))
    (h : distinctAdmissible P d N pk f hs signed = true) :
    f.pks.length = f.ms.length ∧ f.ms.length ≤ N ∧
      AggregateSignature.asigFresh pk f.pks f.ms signed = true := by
  simp only [distinctAdmissible, Bool.and_eq_true, decide_eq_true_eq] at h
  have hlen := ((AggregateSignature.asigFresh_eq_true_iff _ _ _ _).mp h.1.2).1
  exact ⟨hlen, hlen ▸ h.1.1.1, h.1.2⟩

/-- Helper generalizing the exponent law of `succProbability_distinctGame_le_of_banked` to any
`expLaw` within statistical distance `δ` of uniform on `ZMod (P.G₀.order d)`: incurs
`(Qs + Qro + N) * δ` additional loss inside the `2.72 * a` factor (library infrastructure, not a
source inequality). -/
theorem succProbability_distinctGame_le_of_expLaw [Fintype (P.G₀.Carrier d)]
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) {N : ℕ} (A : Forger P d)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) (coin : PMF Bool) {a : ℝ}
    (hcoin : (coin true).toReal = a⁻¹) (ha : (Qs + N : ℝ) ≤ a)
    (expLaw : PMF (ZMod (P.G₀.order d))) {δ : ℝ≥0}
    (hexp : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d))) expLaw δ) :
    (Game.succProbability (distinctGame P d N A) : ℝ) ≤
      2.72 * a * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← bankedReduction P d ψ N A (Qs + Qro + N) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) expLaw
        return decide (z = (α * β) • P.G₀.generator d)) +
        ((Qs + Qro + N : ℕ) : ℝ) * (δ : ℝ)) := by
  simpa only [distinctGame, distinctAdmissible, bankedReduction, pmf_norm, PMF.map,
      Function.comp_def] using
    succProbability_aggGame_le_of_expLaw P d Forgery.pks Forgery.ms A.coins A.forge hA
      (distinctAdmissible P d N) (distinct_admissible_unpack P d)
      (fun α _ => bankedReductionFinish P d ψ N (α • P.G₀.generator d))
      (distinct_hextract P d ψ hψ N) coin hcoin ha expLaw hexp

/-- **Intermediate fixed-group typed ROM step (distinct-message BGLS to co-CDH, arbitrary coin)**
(after [BonehGentryLynnShacham2003]; [BonehShoup2023], Section 15.5.2): not an asymptotic
word-level security theorem (word-level `IsPPT` certification via `bglsDistinctBankedCoCDHAdversary`
and asymptotic security `CoCDH.wordDistinctEufCma_bgls` live in
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`). For any bound `N`, call-bounded
aggregate forger `A` (`Qs` signing calls, `Qro` hash calls), `ZMod q`-linear pairing homomorphism
`ψ : G₁ →ₗ[ZMod q] G₀` with `ψ g₁ = g₀`, and coin with `(coin true).toReal = a⁻¹` and
`Qs + N ≤ a`, the distinct-message forging probability is at most `2.72 * a` times the co-CDH
success probability of `bankedReduction`. -/
theorem succProbability_distinctGame_le_of_banked [Fintype (P.G₀.Carrier d)]
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) {N : ℕ} (A : Forger P d)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) (coin : PMF Bool) {a : ℝ}
    (hcoin : (coin true).toReal = a⁻¹) (ha : (Qs + N : ℝ) ≤ a) :
    (Game.succProbability (distinctGame P d N A) : ℝ) ≤
      2.72 * a * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← bankedReduction P d ψ N A (Qs + Qro + N) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  simpa only [NNReal.coe_zero, mul_zero, add_zero] using
    succProbability_distinctGame_le_of_expLaw P d ψ hψ A hA coin hcoin ha
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))) (CloseTo.refl _)

/-- **Intermediate fixed-group typed ROM step (distinct-message BGLS to co-CDH, no KOSK)**
(after [BonehGentryLynnShacham2003]; [BonehShoup2023], Section 15.5.2): not an asymptotic
word-level security theorem (word-level `IsPPT` certification via `bglsDistinctBankedCoCDHAdversary`
and asymptotic security `CoCDH.wordDistinctEufCma_bgls` live in
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security`). For any nonzero `N`, pairing
homomorphism `ψ : G₁ →ₗ[ZMod q] G₀` with `ψ g₁ = g₀`, and call-bounded aggregate forger `A` (`Qs`
signing queries, `Qro` hash queries), `Game.succProbability (distinctGame P d N A)` is at most
`2.72 * (Qs + N)` times the co-CDH success probability of `bankedReduction` with coin probability
`1 / (Qs + N)`. -/
theorem succProbability_distinctGame_le_coCdh [Fintype (P.G₀.Carrier d)]
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) {N : ℕ} [NeZero N] (A : Forger P d)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (distinctGame P d N A) : ℝ) ≤
      2.72 * (Qs + N : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← bankedReduction P d ψ N A (Qs + Qro + N)
          ((PMF.uniformOfFintype (Fin (Qs + N))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  have hN : 1 ≤ N := NeZero.one_le
  refine succProbability_distinctGame_le_of_banked P d ψ hψ A hA
    ((PMF.uniformOfFintype (Fin (Qs + N))).map fun i => decide (i.val = 0))
    (a := (Qs + N : ℝ)) ?_ le_rfl
  rw [Probability.PMF.map_apply_eq_of_unique _ (a₀ := ⟨0, by omega⟩) (b := true) rfl
    fun _ _ h => Fin.ext (of_decide_eq_true h)]
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_add]

end DistinctMessage

end Cslib.Crypto.BGLS
