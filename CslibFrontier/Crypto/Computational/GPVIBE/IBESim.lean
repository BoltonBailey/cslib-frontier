/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GPVSignature.Security
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

import CslibFrontier.Languages.Probabilistic.Memoize.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.HockeyStick
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# Idealized GPV '08 IBE Adaptive ROM Game Hops (Hops 0 → 3 and Target-Slot Guess 4)

This module formalizes an idealized fixed-parameter `PMF` / `OracleComp` adaptive random-oracle
IND-ID-CPA game `gpvIBEGame` toward the Dual-Regev IBE scheme customarily attributed to
[GentryPeikertVaikuntanathan2008], together with the first game hops reducing
`gpvIBEGame` to the target-slot guessing game `gpvIBEGame4`:

1. `gpvIBE_hop03_advantage_le`: replaces uniform digests by `gpvSyndromeDist D A`, `T.samplePre`
   on supported syndromes `u ∈ (gpvSyndromeDist D keys.1).support` by `gpvCondPre D keys.1 u`,
   and `T.trapGen.fst` by uniform `A`.
2. `gpvIBE_game3_eq_mul_game4`: exact `(q_1 + 1)` target-slot guessing identity.

Scope notes relative to [GentryPeikertVaikuntanathan2008]:
* Encryption uses Dual-Regev mod `2 ^ w` with centered-binomial errors (`LWE.noiseLaw w η`) rather
  than general modulus `q` and discrete-Gaussian noise.
* `gpvIBEHandler` memoizes `Extract(id)` per identity in `kCache` (in contrast to stateless
  `gpvIBE.keyGen`), which is necessary in multi-query adaptive ROM security so repeated
  `Extract(id)` queries return identical keys and do not leak independent kernel preimages.
* Concrete `gpvMPTrapdoorIdeal` instantiation (#13801 item 2) and source-checked
  `CslibFrontierResults/` registration (#13801 item 3) are deferred in #13801 alongside
  #6861, #1213, and #640. (Bibliographic metadata only was checked; the full source PDF
  for the IBE construction was not inspected locally.)

## Main definitions

* `Cslib.Crypto.GPVIBE.GPVIBEOracleSpec`, `Cslib.Crypto.GPVIBE.GPVIBEChallenge`,
  `Cslib.Crypto.GPVIBE.GPVIBEAdversary`, `Cslib.Crypto.GPVIBE.GPVIBEAdversary.QueryBounded`,
  `Cslib.Crypto.GPVIBE.GPVIBEState`: adaptive ROM IND-ID-CPA query-only adversary interface.
* `Cslib.Crypto.GPVIBE.gpvIBEHandler`, `Cslib.Crypto.GPVIBE.gpvIBEGameCore`,
  `Cslib.Crypto.GPVIBE.gpvIBEGame`, `Cslib.Crypto.GPVIBE.gpvTargetSlot`,
  `Cslib.Crypto.GPVIBE.gpvIsTargetKey`: memoized ROM IBE game and canonical target-slot indexing.
* `Cslib.Crypto.GPVIBE.gpvIBEGame3`, `Cslib.Crypto.GPVIBE.gpvIBEGame4`: syndrome-distribution and
  target-slot guessing games.

## Main results

* `Cslib.Crypto.GPVIBE.gpvSyndrome_bind_right_tsum`,
  `Cslib.Crypto.GPVIBE.gpvIBE_hop03_advantage_le`,
  `Cslib.Crypto.GPVIBE.gpvIBE_game3_eq_mul_game4`: modular game-hopping steps for
  `gpvIBE_ideal_ind_id_cpa_advantage_le`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008]
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVSignature
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF _root_.Matrix

/-! ### Adaptive ROM IND-ID-CPA Game Definitions -/

/-- Oracle interface of an adaptive ROM IBE adversary: `.inl id` queries key extraction
`Extract(id)` returning `Fin m → ℤ`; `.inr id` queries the random oracle `H(id)`. -/
abbrev GPVIBEOracleSpec (n m w : ℕ) (ID : Type) : OracleSpec (ID ⊕ ID) :=
  (fun _ : ID => Fin m → ℤ) ⊕ₒ (fun _ : ID => Fin n → ZMod (2 ^ w))

/-- Phase 1 challenge choice of a `GPVIBEAdversary`: target identity `idStar`, challenge bits
`(m₀, m₁)`, and saved state `state`. -/
@[ext]
structure GPVIBEChallenge (ID : Type) where
  /-- Target challenge identity `id*`. -/
  idStar : ID
  /-- Challenge plaintext for `bit = false`. -/
  m₀ : Bool
  /-- Challenge plaintext for `bit = true`. -/
  m₁ : Bool
  /-- Saved adversary state passed to Phase 2. -/
  state : List Bool

/-- A two-stage adaptive ROM IND-ID-CPA adversary against `gpvIBE`. -/
structure GPVIBEAdversary (n m w : ℕ) (ID : Type) where
  /-- Phase 1: given master public key `A`, query `Extract` and `H` and choose
  `(id*, m₀, m₁, state)`. -/
  choose : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
    ProbOracleComp (GPVIBEOracleSpec n m w ID) (GPVIBEChallenge ID)
  /-- Phase 2: given saved state and challenge ciphertext, query `Extract` and `H` and output a
  distinguishing bit. -/
  guess : List Bool → Ciphertext m w → ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool

/-- Query budgets `(q_1, q_2)` on phases 1 and 2 of a `GPVIBEAdversary`. -/
@[expose] def GPVIBEAdversary.QueryBounded {n m w : ℕ} {ID : Type}
    (adv : GPVIBEAdversary n m w ID) (q_1 q_2 : ℕ) : Prop :=
  (∀ A, (adv.choose A).IsQueryBounded q_1) ∧
  (∀ st ct, (adv.guess st ct).IsQueryBounded q_2)

/-- Combined `(H, Extract)` cache state `(hCache, kCache)` for the memoized ROM IBE game. -/
@[ext]
structure GPVIBEState (n m w : ℕ) (ID : Type) where
  /-- Random-oracle digest cache mapping queried identities to `H(id)`. -/
  hCache : List (ID × (Fin n → ZMod (2 ^ w))) := []
  /-- Secret-key extraction cache mapping queried identities to `sk_id`. -/
  kCache : List (ID × (Fin m → ℤ)) := []

/-- Parameterized memoized `(Extract, H)` oracle handler: `H` draws fresh digests from `hDist`,
and `Extract` draws secret keys from `kSampler u` on first query and caches them in `kCache`
(in contrast to stateless `gpvIBE.keyGen`, so repeated `Extract(id)` calls do not leak distinct
short preimages). -/
@[expose] noncomputable def gpvIBEHandler {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID) PMF (GPVIBEOracleSpec n m w ID q)
  | .inl id => fun ⟨hCache, kCache⟩ =>
    (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
      match kCache.lookup id with
      | some e => PMF.pure (e, ⟨hCache', kCache⟩)
      | none => (kSampler u).map fun e => (e, ⟨hCache', (id, e) :: kCache⟩)
  | .inr id => fun ⟨hCache, kCache⟩ =>
    (memoize (fun _ => hDist) id hCache).map fun (u, hCache') => (u, ⟨hCache', kCache⟩)

/-- Generic two-stage ROM IND-ID-CPA game core for a fixed public matrix `A`, digest distribution
`hDist`, and key-extraction kernel `kSampler`. -/
@[expose] noncomputable def gpvIBEGameCore {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (η : ℕ) (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) (adv.choose A) ⟨[], []⟩).bind
    fun (⟨idStar, m₀, m₁, st⟩, ⟨hCache₁, kCache₁⟩) =>
      (memoize (fun _ => hDist) idStar hCache₁).bind fun (uStar, hCache₁') =>
        (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) (adv.guess st ct)
            ⟨hCache₁', kCache₁⟩).map fun (b, st₂) =>
              if (st₂.kCache.lookup idStar).isSome then false else b

/-- The idealized fixed-parameter adaptive ROM IND-ID-CPA security game for `gpvIBE T η`
([GentryPeikertVaikuntanathan2008]), using `T.trapGen`, memoized `T.samplePre`, and
mod-`2 ^ w` centered-binomial `DualRegev.encrypt η` for query-bounded adversaries. -/
@[expose] noncomputable def gpvIBEGame {n m w : ℕ} {Trapdoor ID : Type} [DecidableEq ID]
    (T : GPVTrapdoor n m w Trapdoor) (η : ℕ) (adv : GPVIBEAdversary n m w ID) (bit : Bool) :
    Game :=
  (ProbComp.eval T.trapGen).bind fun (A, tr) =>
    gpvIBEGameCore η A (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
      (fun u => ProbComp.eval (T.samplePre tr u)) adv bit

private example (hDist : PMF (Fin 1 → ZMod (2 ^ 8)))
    (kSampler : (Fin 1 → ZMod (2 ^ 8)) → PMF (Fin 36 → ℤ)) :
    let prog : ProbOracleComp (GPVIBEOracleSpec 1 36 8 (Fin 2)) Bool := do
      let k₁ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inl 0)
      let k₂ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inl 0)
      return decide (k₁ = k₂)
    (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog ⟨[], []⟩).map Prod.fst =
      PMF.pure true := by
  simp [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    gpvIBEHandler, memoize, PMF.map_bind, PMF.bind_map, PMF.bind_const]

private example {Trapdoor : Type} (T : GPVTrapdoor 1 1 1 Trapdoor) :
    let adv₁ : GPVIBEAdversary 1 1 1 (Fin 2) :=
      { choose := fun _ => do
          let _ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 1 1 (Fin 2)) (Sum.inl 1)
          return ⟨1, false, true, []⟩
        guess := fun _ _ => return true }
    let adv₂ : GPVIBEAdversary 1 1 1 (Fin 2) :=
      { choose := fun _ => pure ⟨1, false, true, []⟩
        guess := fun _ _ => do
          let _ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 1 1 (Fin 2)) (Sum.inl 1)
          return true }
    Game.advantage (gpvIBEGame T 1 adv₁ false) (gpvIBEGame T 1 adv₁ true) = 0 ∧
      Game.advantage (gpvIBEGame T 1 adv₂ false) (gpvIBEGame T 1 adv₂ true) = 0 := by
  simp [gpvIBEGame, gpvIBEGameCore, gpvIBEHandler, memoize, Function.comp_def, PMF.map,
    PMF.bind_const]

/-- Canonical target slot in `Fin (q_1 + 1)`: if `idStar` appears in `keys`, returns its
chronological insertion index in `keys.reverse`; otherwise returns `q_1`. -/
@[expose] def gpvTargetSlot {ID : Type} [DecidableEq ID] (q_1 : ℕ) (keys : List ID)
    (idStar : ID) : Fin (q_1 + 1) :=
  let rev := keys.reverse
  if h : rev.idxOf idStar < q_1 ∧ idStar ∈ keys then
    ⟨rev.idxOf idStar, by omega⟩
  else
    ⟨q_1, Nat.lt_succ_self q_1⟩

/-- Check whether `id` is the entry at chronological slot `iStar` of `hCache`. -/
@[expose] def gpvIsTargetKey {n w q_1 : ℕ} {ID : Type} [DecidableEq ID]
    (hCache : List (ID × (Fin n → ZMod (2 ^ w)))) (iStar : Fin (q_1 + 1)) (id : ID) : Bool :=
  if h : iStar.val < hCache.length then
    decide ((hCache.reverse[iStar.val]'(by simpa using h)).1 = id)
  else false

private example :
    gpvTargetSlot 2 ([0, 1] : List (Fin 3)) 1 = ⟨0, by decide⟩ ∧
      gpvTargetSlot 2 ([0, 1] : List (Fin 3)) 0 = ⟨1, by decide⟩ ∧
      gpvTargetSlot 2 ([0, 1] : List (Fin 3)) 2 = ⟨2, by decide⟩ ∧
      gpvIsTargetKey [((1 : Fin 3), (0 : Fin 1 → ZMod (2 ^ 8))), ((0 : Fin 3), 0)]
        (⟨0, by decide⟩ : Fin 3) 0 = true ∧
      gpvIsTargetKey [((1 : Fin 3), (0 : Fin 1 → ZMod (2 ^ 8))), ((0 : Fin 3), 0)]
        (⟨1, by decide⟩ : Fin 3) 1 = true := by
  decide

/-! ### List, Memoization, and Target-Slot Lemmas -/

section SlotLemmas

variable {n w q_1 : ℕ} {ID : Type} [DecidableEq ID]

/-- Extending a cache preserves target-key status at earlier slots. -/
theorem gpvIsTargetKey_mono_cons {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    {iStar : Fin (q_1 + 1)} {id : ID} (x : ID × (Fin n → ZMod (2 ^ w)))
    (h : gpvIsTargetKey hCache iStar id = true) :
    gpvIsTargetKey (x :: hCache) iStar id = true := by
  unfold gpvIsTargetKey at h ⊢
  split_ifs at h with hlt
  simp only [Nat.lt_succ_of_lt hlt, List.length_cons, ↓reduceDIte, List.reverse_cons]
  rwa [List.getElem_append_left (by simpa using hlt)]

/-- Prepending a fresh key matches `gpvIsTargetKey` iff `hCache.length = iStar.val`. -/
theorem gpvIsTargetKey_cons_self {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    {id : ID} (hnone : hCache.lookup id = none)
    (u : Fin n → ZMod (2 ^ w)) (iStar : Fin (q_1 + 1)) :
    gpvIsTargetKey ((id, u) :: hCache) iStar id = decide (hCache.length = iStar.val) := by
  unfold gpvIsTargetKey
  split_ifs with hlt
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hlt) with hlt' | heq
    · have hne : (hCache.reverse[iStar.val]'(by simpa using hlt')).1 ≠ id := fun heq =>
        bne_iff_ne.mp (List.lookup_eq_none_iff.mp hnone _
          (List.mem_reverse.mp (List.getElem_mem (by simpa using hlt')))) heq.symm
      simp only [List.reverse_cons]
      rw [List.getElem_append_left (by simpa using hlt')]
      simp only [decide_eq_false hne, decide_eq_false (Nat.ne_of_gt hlt')]
    · simp [List.reverse_cons, heq]
  · simp [show hCache.length ≠ iStar.val from fun h => hlt (by simp [h])]

/-- Prepending a distinct key preserves `gpvIsTargetKey`. -/
theorem gpvIsTargetKey_cons_ne {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    {id id' : ID} (hne : id' ≠ id) (u : Fin n → ZMod (2 ^ w)) (iStar : Fin (q_1 + 1)) :
    gpvIsTargetKey ((id, u) :: hCache) iStar id' = gpvIsTargetKey hCache iStar id' := by
  unfold gpvIsTargetKey
  by_cases h₂ : iStar.val < hCache.length
  · simp only [h₂, Nat.lt_succ_of_lt h₂, List.length_cons, ↓reduceDIte, List.reverse_cons]
    rw [List.getElem_append_left (by simpa using h₂)]
  · rw [dite_eq_right h₂]
    split_ifs with h₁
    · simp [List.reverse_cons, Nat.eq_of_lt_succ_of_not_lt (List.length_cons ▸ h₁) h₂, hne.symm]
    · rfl

/-- Exact characterization of `gpvTargetSlot = iStar` in terms of `gpvIsTargetKey` and cache
absence. -/
theorem gpvTargetSlot_eq_iff_isTargetKey
    {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    (hnd : (hCache.map Prod.fst).Nodup) (hlen : hCache.length ≤ q_1)
    (iStar : Fin (q_1 + 1)) (idStar : ID) :
    gpvTargetSlot q_1 (hCache.map Prod.fst) idStar = iStar ↔
      (iStar.val < hCache.length ∧ gpvIsTargetKey hCache iStar idStar = true) ∨
      (iStar.val = q_1 ∧ hCache.lookup idStar = none) := by
  unfold gpvTargetSlot gpvIsTargetKey
  have hlook : hCache.lookup idStar = none ↔ idStar ∉ hCache.map Prod.fst := by
    simp only [List.lookup_eq_none_iff, List.mem_map, bne_iff_ne, not_exists, not_and]
    exact ⟨fun h p hp he => h p hp he.symm, fun h p hp he => h p hp he.symm⟩
  by_cases hmem : idStar ∈ hCache.map Prod.fst
  · have hidx_lt : (hCache.map Prod.fst).reverse.idxOf idStar < hCache.length := by
      simpa using List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hmem)
    rw [dite_eq_left ⟨lt_of_lt_of_le hidx_lt hlen, hmem⟩]
    simp only [hlook, hmem, not_true_eq_false, and_false, or_false, Fin.ext_iff]
    refine ⟨fun hval => ⟨hval ▸ hidx_lt, ?_⟩, fun ⟨hlt, htar⟩ => ?_⟩
    · rw [dite_eq_left (hval ▸ hidx_lt), decide_eq_true_eq,
        ← List.getElem_map (f := Prod.fst) (h := by simp [hval ▸ hidx_lt])]
      simpa only [List.map_reverse, ← hval] using
        List.getElem_idxOf (xs := (hCache.map Prod.fst).reverse) (h := by simpa using hidx_lt)
    · rw [dite_eq_left hlt, decide_eq_true_eq] at htar
      simpa only [← List.map_reverse, List.getElem_map, htar] using
        (List.nodup_reverse.mpr hnd).idxOf_getElem iStar.val (by simp [hlt])
  · rw [dite_eq_right (fun h => hmem h.2)]
    simp only [hlook, hmem, not_false_eq_true, and_true, Fin.ext_iff, eq_comm (a := q_1)]
    refine ⟨Or.inr, fun h => h.elim (fun ⟨hlt, htar⟩ => ?_) id⟩
    rw [dite_eq_left hlt, decide_eq_true_eq] at htar
    exact absurd (htar ▸ List.mem_map_of_mem (f := Prod.fst)
      (List.mem_reverse.mp (List.getElem_mem (by simpa using hlt)))) hmem

end SlotLemmas

/-! ### Hops 0 → 3: Replacing `T.samplePre`, `T.trapGen`, and `H` -/

section Hops03

variable {n m w η q_1 q_2 : ℕ} {Trapdoor ID : Type} [DecidableEq ID]

private theorem gpvIBEHandler_preserve_hCache
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (k : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (q : ID ⊕ ID) (st : GPVIBEState n m w ID)
    (hst : ∀ p ∈ st.hCache, p.2 ∈ hDist.support)
    {res : GPVIBEOracleSpec n m w ID q} {st' : GPVIBEState n m w ID}
    (hmem : (res, st') ∈ (gpvIBEHandler hDist k q st).support) :
    ∀ p ∈ st'.hCache, p.2 ∈ hDist.support := by
  rcases q, st with ⟨id | id, ⟨hCache, kCache⟩⟩
  · supp_cases hmem [gpvIBEHandler] with ⟨⟨u, h'⟩, hm, hk⟩
    have hnext := (RandomOracle.memoize_invariant (fun _ => hDist)
      (fun _ v => v ∈ hDist.support) id hCache hst (fun _ hv => hv) (u, h') hm).2
    split at hk
    · supp_cases hk with ⟨-, rfl⟩
      exact hnext
    · supp_cases hk with ⟨_, -, -, rfl⟩
      exact hnext
  · supp_cases hmem [gpvIBEHandler] with ⟨⟨u, h'⟩, hm, _, rfl⟩
    exact (RandomOracle.memoize_invariant (fun _ => hDist)
      (fun _ v => v ∈ hDist.support) id hCache hst (fun _ hv => hv) (u, h') hm).2

private theorem gpvIBEHandler_closeTo_kSampler
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (k₁ k₂ : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) {ε : ℝ≥0∞}
    (hk : ∀ u ∈ hDist.support, CloseTo (k₁ u) (k₂ u) ε)
    (q : ID ⊕ ID) (st : GPVIBEState n m w ID)
    (hst : ∀ p ∈ st.hCache, p.2 ∈ hDist.support) :
    CloseTo (gpvIBEHandler hDist k₁ q st) (gpvIBEHandler hDist k₂ q st) ε := by
  rcases q, st with ⟨id | id, hCache, kCache⟩
  · refine CloseTo.bind_right _ fun ⟨u, h'⟩ hm => ?_
    have hu := (RandomOracle.memoize_invariant (fun _ => hDist)
      (fun _ v => v ∈ hDist.support) id hCache hst (fun _ hv => hv) (u, h') hm).1
    cases kCache.lookup id
    · exact (hk u hu).map _
    · exact (CloseTo.refl _).mono bot_le
  · exact (CloseTo.refl _).mono bot_le

private theorem gpvIBEHandler_closeTo_hDist
    (h₁ h₂ : PMF (Fin n → ZMod (2 ^ w)))
    (k : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) {ε : ℝ≥0∞}
    (hh : CloseTo h₁ h₂ ε) (q : ID ⊕ ID) (st : GPVIBEState n m w ID) :
    CloseTo (gpvIBEHandler h₁ k q st) (gpvIBEHandler h₂ k q st) ε := by
  rcases q, st with ⟨id | id, ⟨hCache, kCache⟩⟩
  · exact (closeTo_memoize _ _ id hCache hh).bind_left _
  · exact (closeTo_memoize _ _ id hCache hh).map _

private theorem gpvIBE_runWith_closeTo_kSampler {α : Type}
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (k₁ k₂ : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) {ε : ℝ≥0∞}
    (hk : ∀ u ∈ hDist.support, CloseTo (k₁ u) (k₂ u) ε)
    {comp : ProbOracleComp (GPVIBEOracleSpec n m w ID) α} {Q : ℕ}
    (hQ : comp.IsQueryBounded Q) {st : GPVIBEState n m w ID}
    (hst : ∀ p ∈ st.hCache, p.2 ∈ hDist.support) :
    CloseTo (ProbOracleComp.runWith (gpvIBEHandler hDist k₁) comp st)
      (ProbOracleComp.runWith (gpvIBEHandler hDist k₂) comp st) (Q * ε) :=
  ProbOracleComp.closeTo_runWith_of_isQueryBounded_of_inv
    (gpvIBEHandler hDist k₁) (gpvIBEHandler hDist k₂)
    (fun s => ∀ p ∈ s.hCache, p.2 ∈ hDist.support)
    (fun q s hs _ _ hm => gpvIBEHandler_preserve_hCache hDist k₁ q s hs hm)
    (gpvIBEHandler_closeTo_kSampler hDist k₁ k₂ hk) hQ hst

private theorem gpvIBEGameCore_closeTo_kSampler
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (k₁ k₂ : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2) (bit : Bool)
    {ε : ℝ≥0∞} (hk : ∀ u ∈ hDist.support, CloseTo (k₁ u) (k₂ u) ε) :
    CloseTo (gpvIBEGameCore η A hDist k₁ adv bit) (gpvIBEGameCore η A hDist k₂ adv bit)
      (((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε) := by
  refine ((gpvIBE_runWith_closeTo_kSampler hDist k₁ k₂ hk (hq.1 A) (st := ⟨[], []⟩) (by simp)).bind
    fun ⟨⟨idStar, _, _, st⟩, ⟨hCache₁, kCache₁⟩⟩ hm1 =>
      CloseTo.bind_right _ fun ⟨uStar, hCache₁'⟩ hm2 => CloseTo.bind_right _ fun ct _ =>
        (gpvIBE_runWith_closeTo_kSampler hDist k₁ k₂ hk (hq.2 st ct) (st := ⟨hCache₁', kCache₁⟩)
          (RandomOracle.memoize_invariant (fun _ => hDist) (fun _ v => v ∈ hDist.support)
            idStar hCache₁ (ProbOracleComp.runWith_invariant _ _
              (fun q s hs _ _ hm => gpvIBEHandler_preserve_hCache hDist k₂ q s hs hm)
              (adv.choose A) ⟨[], []⟩ (by simp) _ _ hm1)
            (fun _ hv => hv) (uStar, hCache₁') hm2).2).map _).mono
    (le_of_eq (by rw [Nat.cast_add, add_mul]))

private theorem gpvIBEGameCore_closeTo_hDist
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (h₁ h₂ : PMF (Fin n → ZMod (2 ^ w)))
    (k : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2) (bit : Bool)
    {ε : ℝ≥0∞} (hh : CloseTo h₁ h₂ ε) :
    CloseTo (gpvIBEGameCore η A h₁ k adv bit) (gpvIBEGameCore η A h₂ k adv bit)
      (((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * ε) := by
  refine ((ProbOracleComp.closeTo_runWith_of_isQueryBounded
      (gpvIBEHandler_closeTo_hDist h₁ h₂ k hh) (hq.1 A) ⟨[], []⟩).bind
    fun ⟨⟨idStar, _, _, st⟩, ⟨hCache₁, kCache₁⟩⟩ _ =>
      (closeTo_memoize _ _ idStar hCache₁ hh).bind fun ⟨_, hCache₁'⟩ _ =>
        CloseTo.bind_right _ fun ct _ =>
          (ProbOracleComp.closeTo_runWith_of_isQueryBounded
            (gpvIBEHandler_closeTo_hDist h₁ h₂ k hh) (hq.2 st ct) ⟨hCache₁', kCache₁⟩).map _).mono
    (le_of_eq <| by
      push_cast
      ring)

/-- Game 3: uniform `A`, all digests from `gpvSyndromeDist D A`, all keys from `gpvCondPre D A`. -/
noncomputable def gpvIBEGame3 (D : PMF (Fin m → ℤ)) (η : ℕ)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    gpvIBEGameCore η A (gpvSyndromeDist D A) (gpvCondPre D A) adv bit

private theorem gpvSyndrome_err_tsum_le {n m w : ℕ}
    (D : PMF (Fin m → ℤ)) {ε_syn : ℝ≥0}
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    (∑' A, PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) A *
      ENNReal.ofReal (dist (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
        (gpvSyndromeDist D A))) ≤ ε_syn := by
  classical
  refine le_trans (le_of_eq ?_) (closeTo_iff_ofReal_dist_le.mp hsyn)
  rw [PMF.dist_bind_pair, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg dist_nonneg]
  exact Finset.sum_congr rfl fun A _ => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- Averaging per-matrix syndrome closeness over uniform `A` lifts a joint closeness hypothesis
`hsyn` for `(A, Unif)` vs `(A, gpvSyndromeDist D A)` to any constant amplification `c * ε_syn`. -/
theorem gpvSyndrome_bind_right_tsum {n m w : ℕ} {α : Type}
    (D : PMF (Fin m → ℤ)) {ε_syn : ℝ≥0}
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn)
    (c : ℝ≥0∞) {f g : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → PMF α}
    (hstep : ∀ A err,
      CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) (gpvSyndromeDist D A) err →
      CloseTo (f A) (g A) (c * err)) :
    CloseTo ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind f)
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind g)
      (c * ε_syn) := by
  refine (CloseTo.bind_right_tsum _ fun A _ =>
    hstep A _ (closeTo_iff_ofReal_dist_le.mpr le_rfl)).mono ?_
  simp_rw [mul_left_comm _ c]
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (gpvSyndrome_err_tsum_le D hsyn) bot_le

private theorem gpvIBE_hop03_closeTo
    (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2)
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn)
    (bit : Bool) :
    CloseTo (gpvIBEGame T η adv bit) (gpvIBEGame3 D η adv bit)
      ((ε_keyGen + ((q_1 + q_2 : ℕ) : ℝ≥0) * ε_pre +
        ((q_1 + q_2 + 1 : ℕ) : ℝ≥0) * ε_syn : ℝ≥0) : ℝ≥0∞) := by
  classical
  intro s
  let μT := ProbComp.eval T.trapGen
  let unifA := PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
  let unifU := PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))
  let err A : ℝ≥0∞ := ENNReal.ofReal (dist unifU (gpvSyndromeDist D A))
  let g3 A := gpvIBEGameCore η A (gpvSyndromeDist D A) (gpvCondPre D A) adv bit
  let f A : ℝ≥0∞ := min 1 ((g3 A).toOuterMeasure s + ((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * err A)
  have hpoint (keys) (hk : keys ∈ μT.support) :
      (gpvIBEGameCore η keys.1 unifU
          (fun u => ProbComp.eval (T.samplePre keys.2 u)) adv bit).toOuterMeasure s ≤
        f keys.1 + ((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre := by
    rw [show f keys.1 + _ = min _ _ from (min_add_add_right ..).symm, le_min_iff]
    exact ⟨(PMF.toOuterMeasure_le_one _ s).trans le_self_add,
      (((gpvIBEGameCore_closeTo_hDist (η := η) keys.1 unifU (gpvSyndromeDist D keys.1) _ adv hq bit
          (closeTo_iff_ofReal_dist_le.mpr le_rfl)).trans
        (gpvIBEGameCore_closeTo_kSampler (η := η) keys.1 _ _ (gpvCondPre D keys.1) adv hq bit
          (hpre keys hk))) s).trans_eq (add_assoc ..).symm⟩
  calc (gpvIBEGame T η adv bit).toOuterMeasure s
      ≤ (∑' A, (μT.map Prod.fst) A * f A) + ((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre := by
        rw [gpvIBEGame, PMF.toOuterMeasure_bind_apply]
        refine (PMF.tsum_mul_mono_support μT hpoint).trans_eq ?_
        simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_map_mul, μT.tsum_coe, one_mul]
    _ ≤ (∑' A, unifA A * ((g3 A).toOuterMeasure s + ((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * err A)) +
          ε_keyGen + ((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre := by
        refine add_le_add ((PMF.tsum_mul_le_add_of_closeTo hkey fun _ => min_le_left _ _).trans ?_)
          le_rfl
        gcongr with A
        exact min_le_right _ _
    _ ≤ _ := by
        simp_rw [mul_add, tsum_add, mul_left_comm (unifA _) _ _, ENNReal.tsum_mul_left,
          ← PMF.toOuterMeasure_bind_apply]
        have := gpvSyndrome_err_tsum_le D hsyn
        refine (by gcongr : _ ≤ (unifA.bind g3).toOuterMeasure s +
          ((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * ε_syn + ε_keyGen +
            ((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre).trans_eq ?_
        push_cast
        ac_rfl

/-- Combined Hop 0 → 3 advantage bound replacing uniform `H`, `T.samplePre` on supported
syndromes `u ∈ (gpvSyndromeDist D keys.1).support`, and `T.trapGen`. -/
theorem gpvIBE_hop03_advantage_le
    (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2)
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    Game.advantage (gpvIBEGame T η adv false) (gpvIBEGame T η adv true) ≤
      Game.advantage (gpvIBEGame3 D η adv false) (gpvIBEGame3 D η adv true) +
        2 * ε_keyGen + 2 * ((q_1 + q_2 : ℕ) : ℝ≥0) * ε_pre +
        2 * ((q_1 + q_2 + 1 : ℕ) : ℝ≥0) * ε_syn := by
  have hadv (bit : Bool) := Game.closeTo_iff_advantage_le.1
    (gpvIBE_hop03_closeTo (η := η) T D adv hq hkey hpre hsyn bit)
  game_trans [gpvIBEGame3 D η adv false, gpvIBEGame3 D η adv true] using
    [hadv false, le_rfl, hadv true]

end Hops03

/-! ### Game 4: Exact `(q_1 + 1)` Target-Slot Guessing -/

section Hop34

variable {n m w η q_1 : ℕ} {ID : Type} [DecidableEq ID]

/-- Game 4: Game 3 conditioned on independent uniform guess `iStar = gpvTargetSlot`. -/
@[expose] noncomputable def gpvIBEGame4 (D : PMF (Fin m → ℤ)) (η q_1 : ℕ)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
      (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
        (adv.choose A) ⟨[], []⟩).bind fun (⟨idStar, m₀, m₁, st⟩, ⟨hCache₁, kCache₁⟩) =>
          (memoize (fun _ => gpvSyndromeDist D A) idStar hCache₁).bind fun (uStar, hCache₁') =>
            (ProbComp.eval (DualRegev.encrypt η ⟨A, uStar⟩ (if bit then m₁ else m₀))).bind fun ct =>
              (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
                (adv.guess st ct) ⟨hCache₁', kCache₁⟩).map fun (b, st₂) =>
                  decide (gpvTargetSlot q_1 (hCache₁.map Prod.fst) idStar = iStar) &&
                    if (st₂.kCache.lookup idStar).isSome then false else b

/-- Exact `(q_1 + 1)`-scaling between Game 3 and Game 4. -/
theorem gpvIBE_game3_eq_mul_game4 (D : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID) :
    Game.advantage (gpvIBEGame3 D η adv false) (gpvIBEGame3 D η adv true) =
      ((q_1 + 1 : ℕ) : ℝ≥0) *
        Game.advantage (gpvIBEGame4 D η q_1 adv false) (gpvIBEGame4 D η q_1 adv true) := by
  have hprob (bit : Bool) :
      Game.succProbability (gpvIBEGame4 D η q_1 adv bit) =
        (((q_1 + 1 : ℕ) : ℝ≥0)⁻¹) * Game.succProbability (gpvIBEGame3 D η adv bit) := by
    rw [← ENNReal.coe_inj, ENNReal.coe_mul, Game.coe_succProbability_ennreal,
      Game.coe_succProbability_ennreal, ENNReal.coe_inv (by positivity), ENNReal.coe_natCast]
    unfold gpvIBEGame4 gpvIBEGame3 gpvIBEGameCore
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun A => ?_
    rw [mul_left_comm]
    congr 1
    rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ⟨⟨idStar, _, _, _⟩, ⟨hCache₁, _⟩⟩ => ?_
    rw [mul_left_comm]
    congr 1
    rw [PMF.bind_apply, tsum_eq_single (gpvTargetSlot q_1 (hCache₁.map Prod.fst) idStar)
      (fun _ hi => by simp [Ne.symm hi])]
    simp [PMF.uniformOfFintype_apply]
  apply NNReal.eq
  have hpos : (0 : ℝ) < ((q_1 + 1 : ℕ) : ℝ) := by positivity
  rw [Game.coe_advantage, NNReal.coe_mul, Game.coe_advantage, hprob false, hprob true,
    NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hpos.le), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

end Hop34

end Cslib.Crypto.GPVIBE
