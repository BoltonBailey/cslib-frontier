/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.ROMINDCCA2
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Languages.Probabilistic.Traverse.FindM
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Traditional-Leg ROM IND-CCA2 Security for the Universal Nominal-Group Combiner (UG)

This module proves the table-to-cache simulation for `hybridROMSimHandler` (`ROMINDCCA2.lean`),
the shared Phase-1/Phase-2 bad-event decomposition, and the traditional-leg KDF random-oracle
pre+post-challenge IND-CCA2 theorem for the universal nominal-group hybrid KEM combiner UG
(`qsfWordContext`) of [ConnollyBarnesGrubbs2026], Sections 5.3 and 6.2.1, and PR `#130`
Sections 5.7, 6.1.3 (`EncodedGapDH`), and 6.4.1 (commits `7f5e2c605c22` and `f66e61012992`):

1. **Context-binding and table-to-cache simulation (`simTableToCache`,
   `run_romSim_map_cache`)**: whenever `ctx` binds `ct_T` on admissible PQ ciphertexts
   (`ContextBindsTradCT P ctx`, satisfied by both `qsfWordContext` with length-admissible PQ
   ciphertexts and `c2priWordContext` with `fun _ _ => True`), running `hybridROMSimHandler`
   against `encodedDDHFunctionOracle F E d b` (for `b ≠ 0`) simulates the lazy KDF random oracle
   `hybridROMOracleHandler` identically under `simTableToCache`.
2. **Shared bad-event decomposition (`romSim_phase2_hit_cases`, `eval_extractEncodedDHWord_of_mem`,
   `phase1_hit_avg_le`, `exists_phase1_queryBound`)**: reused directly by CG in
   `CslibFrontier/Crypto/Protocols/KEM/HybridCombiner/CGROMINDCCA2.lean`.
3. **UG traditional leg (`EncodedGapDH.ugROMINDCCA2`)**: because `qsfWordContext` binds both
   `ct_PQ` and `ct_T`, no Phase-2 `.decaps` query can hit `q*` (the only candidate ciphertext is
   `chalCT`, rejected by Phase 2). Every `q*` hit therefore either yields `ss_T*` from a `.kdf`
   entry (winning `EncodedGapDH` via `hybridROMToEncodedGapDH`) or matches one of at most `Q₁ n`
   Phase-1 `.decaps` entries against the independent uniform challenge `a • g` (probability
   `≤ Q₁ n / F.order d`, negligible by `EncodedGapDH.negligible_expected_inv_order`). No `C2PRI`
   or binding assumption on `kemPQ` is required.

## Formal-setting deviations from [ConnollyBarnesGrubbs2026]

Relative to [ConnollyBarnesGrubbs2026], Sections 5.3 and 6.2.1, and PR `#130` Sections 6.1.3 and
6.4.1:
* **Classical ROM, prime-order group, and approximate scalars:** works in the classical lazy ROM
  (not QROM) over a prime-order `DecodablePrimeOrderGroupFamily`, with honest exponents sampled via
  `F.sampleExp` (within `1 / 2 ^ n` of uniform on `ZMod (F.order d)`, including `0`).
* **Arbitrary setup with `hDescBound`:** `EncodedGapDH.ugROMINDCCA2` quantifies over an arbitrary
  group-parameter distribution `setup : ℕ → PMF F.Desc` together with an explicit polynomial
  support-length bound `hDescBound` (rather than requiring a PPT setup sampler `setupProb`) so the
  uniform strict oracle-PPT Phase-1 query bound applies uniformly across `(setup n).support`.
* **Encodings, key format, `n`-bit `ss_PQ`, and game conventions:** uses expanded `(pk, sk)` keys,
  framed bit-string encodings (`encKDFInput`, `encHybridCiphertext`), an infallible closed `WordKEM`
  `kemPQ` whose `hWF : kemPQ.WellFormed` premise fixes `kemPQ`'s shared-secret length to `n` bits
  (matching `INDCCA2.lean` and `CKINDCCA2.lean`), returns `PMF.pure false` when
  `E.toSharedSecret d ((a * b) • F.generator d) = none`, states two-experiment advantage
  (`Adv_CCA' = 2 * Adv_CCA`), leaves correctness/efficiency unbundled, and provides no bridge to
  `Frameworks.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ContextBindsTradCT`: context ciphertext-binding
  predicate for traditional ciphertexts parameterized by an admissible PQ-ciphertext predicate.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.simTableToCache`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ValidROMSimEntry`: table-to-cache representation
  and entry-validity invariant for `hybridROMSimHandler`.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.run_romSim_map_cache`: exact distributional
  equivalence between `hybridROMSimHandler` (under `encodedDDHFunctionOracle`) and
  `hybridROMOracleHandler`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.romSim_phase2_hit_cases`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.eval_extractEncodedDHWord_of_mem`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.phase1_hit_avg_le`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.exists_phase1_queryBound`: shared bad-event
  decomposition and Phase-1 collision bounds reused by UG and CG.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.EncodedGapDH.ugROMINDCCA2`: pre+post-challenge ROM
  IND-CCA2 security of UG from `EncodedGapDH` alone.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 5.3, 6.1.3, 6.2.1, and PR `#130` Sections 5.7
  and 6.4.1 (commits `7f5e2c605c22` and `f66e61012992`).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], 3rd edition,
  §12.4.4, Theorem 12.22.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Context Ciphertext Binding & Table-to-Cache Simulation -/

/-- A combiner context binds `ct₂` on PQ ciphertexts satisfying `P` when equal context words under
the same `(n, pkPQ, pkT)` force equal traditional ciphertexts. -/
@[expose] def ContextBindsTradCT (P : ℕ → List Bool → Prop)
    (ctx : ContextInput → List Bool) : Prop :=
  ∀ n pkPQ pkT ctPQ₁ ctPQ₂ ctT₁ ctT₂,
    P n ctPQ₁ → P n ctPQ₂ →
    ctx ⟨n, ctPQ₁, ctT₁, pkPQ, pkT⟩ = ctx ⟨n, ctPQ₂, ctT₂, pkPQ, pkT⟩ →
    ctT₁ = ctT₂

/-- A combiner context binds both `ct₁` and `ct₂` when equal context words under the same
`(n, pkPQ, pkT)` and `kemPQ.ctLen n`-bit PQ ciphertexts force equal `(ctPQ, ctT)`. -/
private def ContextBindsBothCT (kemPQ : WordKEM) (ctx : ContextInput → List Bool) : Prop :=
  ∀ n pkPQ pkT ctPQ₁ ctPQ₂ ctT₁ ctT₂,
    ctPQ₁.length = kemPQ.ctLen n → ctPQ₂.length = kemPQ.ctLen n →
    ctx ⟨n, ctPQ₁, ctT₁, pkPQ, pkT⟩ = ctx ⟨n, ctPQ₂, ctT₂, pkPQ, pkT⟩ →
    ctPQ₁ = ctPQ₂ ∧ ctT₁ = ctT₂

/-- `qsfWordContext label` binds both `ct_PQ` and `ct_T`. -/
private theorem contextBindsBothCT_qsf (kemPQ : WordKEM) (label : ℕ → List Bool) :
    ContextBindsBothCT kemPQ (qsfWordContext label) := by
  intro n pkPQ pkT ctPQ₁ ctPQ₂ ctT₁ ctT₂ h1 h2 heq
  simp only [qsfWordContext, List.append_assoc] at heq
  obtain ⟨hctPQ, hrest⟩ := List.append_inj heq (h1.trans h2.symm)
  exact ⟨hctPQ, List.append_cancel_right hrest⟩

/-- Binding both ciphertexts implies binding the traditional ciphertext on fixed-length PQ
ciphertexts. -/
private theorem ContextBindsBothCT.bindsTradCT {kemPQ : WordKEM} {ctx : ContextInput → List Bool}
    (h : ContextBindsBothCT kemPQ ctx) :
    ContextBindsTradCT (fun n ct => ct.length = kemPQ.ctLen n) ctx :=
  fun n pkPQ pkT ctPQ₁ ctPQ₂ ctT₁ ctT₂ h1 h2 heq => (h n pkPQ pkT ctPQ₁ ctPQ₂ ctT₁ ctT₂ h1 h2 heq).2

/-- The KDF query word represented by one `HybridROMSimEntry` under secret scalar `b`. -/
private def simEntryKey (F : DecodablePrimeOrderGroupFamily) (E : SharedSecretEncoding F)
    (d : F.Desc) (b : ZMod (F.order d)) (e : HybridROMSimEntry) : Option (List Bool) :=
  if e.isDecaps then
    (F.decode d e.wordB).bind fun U =>
      (E.toSharedSecret d (b • U)).map fun ssT => encKDFInput ⟨e.wordA, ssT, e.wordC⟩
  else some e.wordA

/-- Convert a `HybridROMSimEntry` list into the lazy KDF random-oracle cache it represents
(first-entry-wins, matching `List.findSomeM?`). -/
def simTableToCache (F : DecodablePrimeOrderGroupFamily) (E : SharedSecretEncoding F)
    (d : F.Desc) (b : ZMod (F.order d)) :
    List HybridROMSimEntry → RandomOracle.Cache (fun _ : List Bool => List Bool)
  | [] => fun _ => none
  | e :: rest => fun q =>
    if simEntryKey F E d b e == some q then some e.key
    else simTableToCache F E d b rest q

/-- The empty simulation table represents the everywhere-`none` random-oracle cache. -/
@[simp] theorem simTableToCache_nil (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (d : F.Desc) (b : ZMod (F.order d)) :
    simTableToCache F E d b [] = fun _ => none := by
  simp [simTableToCache]

/-- Validity invariant satisfied by every table entry produced by `hybridROMSimHandler` when
`b ≠ 0`: every `.decaps` entry carries a nonzero encoded group element `U` with `E.toSharedSecret`
defined on `b • U`, plus a valid PQ ciphertext `ctPQ` with `kemPQ.decaps n skPQ ctPQ = some wordA`
and `wordC = ctx ...`. -/
def ValidROMSimEntry (F : DecodablePrimeOrderGroupFamily) (E : SharedSecretEncoding F)
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (n : ℕ) (d : F.Desc)
    (pkPQ skPQ pkT : List Bool) (b : ZMod (F.order d)) (e : HybridROMSimEntry) : Prop :=
  e.isDecaps = true →
    (∃ U : F.Carrier d, U ≠ 0 ∧ e.wordB = F.encode d U ∧ (E.toSharedSecret d (b • U)).isSome) ∧
    (∃ ctPQ : List Bool, kemPQ.ctSpace n ctPQ = true ∧ kemPQ.decaps n skPQ ctPQ = some e.wordA ∧
      e.wordC = ctx ⟨n, ctPQ, e.wordB, pkPQ, pkT⟩)

private theorem simTableToCache_ne_none_iff {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {d : F.Desc} {b : ZMod (F.order d)}
    {t : List HybridROMSimEntry} {q : List Bool} :
    simTableToCache F E d b t q ≠ none ↔ ∃ e ∈ t, simEntryKey F E d b e = some q := by
  induction t with
  | nil => simp [simTableToCache]
  | cons e rest ih =>
    simp only [simTableToCache]
    by_cases h : simEntryKey F E d b e = some q
    · simp [h]
    · have hne : (simEntryKey F E d b e == some q) = false := beq_eq_false_iff_ne.mpr h
      simp only [hne, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, exists_eq_or_imp, h,
        false_or]

private theorem simTableToCache_cons_update {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {d : F.Desc} {b : ZMod (F.order d)}
    {t : List HybridROMSimEntry} {e : HybridROMSimEntry} {q : List Bool}
    (hk : simEntryKey F E d b e = some q) :
    simTableToCache F E d b (e :: t) =
      Function.update (simTableToCache F E d b t) q (some e.key) := by
  funext q'
  by_cases h : q' = q
  · subst h; simp [simTableToCache, hk]
  · simp [simTableToCache, hk, h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

private theorem eval_run_kdfDDHMatch {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {d : F.Desc} {b : ZMod (F.order d)}
    {U : F.Carrier d} {w ssPQ ssT ctxW key : List Bool}
    (hssT : E.toSharedSecret d (b • U) = some ssT) :
    ProbComp.eval ((match decKDFInputWord w with
      | some x =>
        if x.ss₁ == ssPQ && x.ctx == ctxW then
          (fun ok : Bool => if ok then some key else none) <$> queryDDHWord (F.encode d U) x.ss₂
        else pure none
      | none => pure none).run
        fun req => pure (encodedDDHFunctionOracle F E d b req.2)) =
      PMF.pure (if w = encKDFInput ⟨ssPQ, ssT, ctxW⟩ then some key else none) := by
  cases hd : decKDFInputWord w with
  | none =>
    have hne : w ≠ encKDFInput ⟨ssPQ, ssT, ctxW⟩ := fun h => by
      rw [h, decKDFInputWord_enc] at hd; cases hd
    simp only [hne, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure]
  | some x =>
    have hw : w = encKDFInput x := (decKDFInputWord_eq_some_iff w x).mp hd
    subst hw
    by_cases h1 : (x.ss₁ == ssPQ && x.ctx == ctxW) = true
    · obtain ⟨hss1, hctx⟩ := Bool.and_eq_true_iff.mp h1
      simp only [h1, ↓reduceIte, ProbOracleComp.run_map, run_queryDDHWord_encoded,
        encodedDDHOraclePred_encode, hssT, Option.some.injEq, map_pure, ProbComp.eval_pure,
        encKDFInput.injective.eq_iff]
      rcases x with ⟨x1, x2, x3⟩
      simp only [beq_iff_eq] at hss1 hctx
      by_cases h2 : ssT = x2 <;> simp [hss1, hctx, h2, eq_comm]
    · have hne : encKDFInput x ≠ encKDFInput ⟨ssPQ, ssT, ctxW⟩ := fun heq => by
        have hx := encKDFInput.injective heq; cases x
        simp only [KDFInput.mk.injEq] at hx; exact h1 (by simp [hx.1, hx.2.2])
      simp only [h1, Bool.false_eq_true, ↓reduceIte, hne, ProbOracleComp.run_pure,
        ProbComp.eval_pure]

private theorem eval_run_romKdfSelect {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {kemPQ : WordKEM} {ctx : ContextInput → List Bool}
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT : List Bool} {b : ZMod (F.order d)}
    (w : List Bool) {e : HybridROMSimEntry}
    (he : ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e) :
    ProbComp.eval ((romKdfSelect w e).run
        fun req => pure (encodedDDHFunctionOracle F E d b req.2)) =
      PMF.pure (if simEntryKey F E d b e == some w then some e.key else none) := by
  cases hdec : e.isDecaps
  · simp only [romKdfSelect, simEntryKey, hdec, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.run_pure, ProbComp.eval_pure]
    by_cases hw : e.wordA = w <;> simp [hw]
  · obtain ⟨⟨U, _, hB, hss⟩, _⟩ := he hdec
    obtain ⟨ssT, hssT⟩ := Option.isSome_iff_exists.mp hss
    have hkey : simEntryKey F E d b e = some (encKDFInput ⟨e.wordA, ssT, e.wordC⟩) := by
      simp [simEntryKey, hdec, hB, F.decode_encode, hssT]
    simp only [romKdfSelect, hdec, ↓reduceIte, hkey, hB]
    refine (eval_run_kdfDDHMatch (w := w) (ssPQ := e.wordA) (ctxW := e.wordC) (key := e.key)
      hssT).trans ?_
    by_cases h : w = encKDFInput ⟨e.wordA, ssT, e.wordC⟩
    · simp only [h, ↓reduceIte, beq_self_eq_true]
    · have hne : (some (encKDFInput ⟨e.wordA, ssT, e.wordC⟩) == some w) = false :=
        beq_eq_false_iff_ne.mpr fun heq => h (Option.some.inj heq).symm
      simp only [h, hne, Bool.false_eq_true, ↓reduceIte]

private theorem eval_run_romDecapsSelect {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {kemPQ : WordKEM} {ctx : ContextInput → List Bool}
    {P : ℕ → List Bool → Prop} (hP : ∀ n ctPQ, kemPQ.ctSpace n ctPQ = true → P n ctPQ)
    (hBind : ContextBindsTradCT P ctx)
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT : List Bool} {b : ZMod (F.order d)}
    {ssPQ ctPQ ssT : List Bool} {U : F.Carrier d}
    (hsp : kemPQ.ctSpace n ctPQ = true) (hssT : E.toSharedSecret d (b • U) = some ssT)
    {e : HybridROMSimEntry} (he : ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e) :
    let ctT := F.encode d U
    let ctxW := ctx ⟨n, ctPQ, ctT, pkPQ, pkT⟩
    ProbComp.eval ((romDecapsSelect ssPQ ctT ctxW e).run
        fun req => pure (encodedDDHFunctionOracle F E d b req.2)) =
      PMF.pure (if simEntryKey F E d b e == some (encKDFInput ⟨ssPQ, ssT, ctxW⟩)
        then some e.key else none) := by
  intro ctT ctxW
  cases hdec : e.isDecaps
  · simp only [romDecapsSelect, simEntryKey, hdec, Bool.false_eq_true, ↓reduceIte, ctT]
    refine (eval_run_kdfDDHMatch (w := e.wordA) (ssPQ := ssPQ) (ctxW := ctxW) (key := e.key)
      hssT).trans ?_
    by_cases h : e.wordA = encKDFInput ⟨ssPQ, ssT, ctxW⟩
    · simp only [h, ↓reduceIte, beq_self_eq_true]
    · have hne : (some e.wordA == some (encKDFInput ⟨ssPQ, ssT, ctxW⟩)) = false :=
        beq_eq_false_iff_ne.mpr fun heq => h (Option.some.inj heq)
      simp only [h, hne, Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨⟨Ue, _, hBe, hsse⟩, ⟨ctPQe, hspe, _, hctxe⟩⟩ := he hdec
    obtain ⟨ssTe, hssTe⟩ := Option.isSome_iff_exists.mp hsse
    have hkey : simEntryKey F E d b e = some (encKDFInput ⟨e.wordA, ssTe, e.wordC⟩) := by
      simp [simEntryKey, hdec, hBe, F.decode_encode, hssTe]
    simp only [romDecapsSelect, hdec, ↓reduceIte, hkey, ProbOracleComp.run_pure, ProbComp.eval_pure]
    congr 1; apply if_congr _ rfl rfl
    simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, encKDFInput.injective.eq_iff,
      KDFInput.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hB⟩, hC⟩
      have hUeq : Ue = U := F.encode_injective d (hBe.symm.trans hB)
      rw [hUeq] at hssTe; exact ⟨rfl, Option.some.inj (hssTe.symm.trans hssT), hC⟩
    · rintro ⟨rfl, _, hctxEq⟩
      have hBeq : e.wordB = ctT := hBind n pkPQ pkT ctPQe ctPQ e.wordB ctT
        (hP n ctPQe hspe) (hP n ctPQ hsp) (hctxe.symm.trans hctxEq)
      exact ⟨⟨rfl, hBeq⟩, hctxEq⟩

private theorem eval_run_romSimLookup_map_cache (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (d : F.Desc) (b : ZMod (F.order d))
    (m : ℕ) (q : List Bool)
    (select : HybridROMSimEntry → FunctionOracleComp Unit (Option (List Bool)))
    (mkEntry : List Bool → HybridROMSimEntry) (table : List HybridROMSimEntry)
    (hsel : ∀ e ∈ table, ProbComp.eval ((select e).run
        fun req => pure (encodedDDHFunctionOracle F E d b req.2)) =
      PMF.pure (if simEntryKey F E d b e == some q then some e.key else none))
    (hmkKey : ∀ k, (mkEntry k).key = k)
    (hmkEntry : ∀ k, simEntryKey F E d b (mkEntry k) = some q) :
    (ProbComp.eval ((romSimLookup m select mkEntry table).run
        fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
        (fun (k, t') => (k, simTableToCache F E d b t')) =
      RandomOracle.answer (fun _ => BitString.uniformList m) q (simTableToCache F E d b table) := by
  have hfind : ∀ t : List HybridROMSimEntry,
      (t.find? fun e => simEntryKey F E d b e == some q).map HybridROMSimEntry.key =
      simTableToCache F E d b t q := fun t => by
    induction t with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.find?_cons, simTableToCache]
      cases simEntryKey F E d b e == some q
      · exact ih
      · rfl
  simp only [romSimLookup, ProbOracleComp.run_bind, ProbComp.eval_bind,
    ProbOracleComp.eval_run_findSomeM?_eq_find? _ select _ HybridROMSimEntry.key table hsel,
    hfind table, PMF.pure_bind, RandomOracle.answer]
  cases simTableToCache F E d b table q with
  | some k => simp
  | none =>
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
      ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
    rw [PMF.map]; congr 1; funext k
    simp only [Function.comp_apply, simTableToCache_cons_update (hmkEntry k), hmkKey k]

/-- `hybridROMSimHandler` preserves `ValidROMSimEntry` across every step when `b ≠ 0`. -/
theorem hybridROMSimHandler_preserves_valid {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT : List Bool} {b : ZMod (F.order d)} (hb : b ≠ 0)
    (ctChal? : Option (List Bool)) (req : HybridROMOp × List Bool)
    (table : List HybridROMSimEntry)
    (hvalid : ∀ e ∈ table, ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e)
    (res : List Bool × List HybridROMSimEntry)
    (hres : res ∈ (ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
      pkPQ skPQ pkT ctChal? req table).run
      fun q => pure (encodedDDHFunctionOracle F E d b q.2))).support) :
    ∀ e ∈ res.2, ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e := by
  rcases hybridROMSimHandler_table_cases
      (OracleComp.mem_support_of_mem_support_evalWith
        (ProbOracleComp.eval_run_eq_evalWith _ _ ▸ hres)) with
    heq | ⟨_, _, hcase⟩
  · exact heq ▸ hvalid
  · rcases hcase with ⟨_, heq⟩ | ⟨_, _, _, hsp, hElem, ssPQ, hdec, ⟨_, _, _, heq⟩ | ⟨hnz, heq⟩⟩
    · intro e he
      rcases List.mem_cons.mp (heq ▸ he) with rfl | hm
      · exact fun h => nomatch h
      · exact hvalid e hm
    · intro e he
      rcases List.mem_cons.mp (heq ▸ he) with rfl | hm
      · exact fun h => nomatch h
      · exact hvalid e hm
    · intro e he
      rcases List.mem_cons.mp (heq ▸ he) with rfl | hm
      · intro _
        obtain ⟨U, hUenc⟩ := (F.isElem_eq_true_iff d _).mp hElem
        have hUnz : U ≠ 0 := fun h0 => hnz (by rw [← hUenc, h0])
        exact ⟨⟨U, hUnz, hUenc.symm, hNonzero d _ (smul_ne_zero hb hUnz)⟩,
          ⟨(decHybridCiphertext.decode req.2).pq, hsp, hdec, rfl⟩⟩
      · exact hvalid e hm

private theorem map_post_romSimLookup {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {d : F.Desc} {b : ZMod (F.order d)} {m : ℕ} {q : List Bool}
    {select : HybridROMSimEntry → FunctionOracleComp Unit (Option (List Bool))}
    {mkEntry : List Bool → HybridROMSimEntry} {table : List HybridROMSimEntry}
    (hlk : (ProbComp.eval ((romSimLookup m select mkEntry table).run
        fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
        (fun (k, t') => (k, simTableToCache F E d b t')) =
      RandomOracle.answer (fun _ => BitString.uniformList m) q (simTableToCache F E d b table)) :
    (ProbComp.eval (ProbOracleComp.run
        (do let r ← romSimLookup m select mkEntry table
            return (encSilentOption encBits (some r.1), r.2))
        fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
        (fun (r, t') => (r, simTableToCache F E d b t')) =
      ProbOracleComp.runWith (RandomOracle.answer fun _ => BitString.uniformList m)
        ((fun k => encSilentOption encBits (some k)) <$> ProbOracleComp.query q)
        (simTableToCache F E d b table) := by
  have hpost := congrArg (PMF.map (Prod.map (fun k => encSilentOption encBits (some k)) id)) hlk
  simpa only [ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def, Prod.map_apply,
    id_eq, PMF.map, PMF.bind_bind, PMF.pure_bind] using hpost

/-- Single-step state-map simulation: `hybridROMSimHandler` maps under `simTableToCache` to
`hybridROMOracleHandler` on valid tables when `b ≠ 0`. -/
theorem hybridROMSimHandler_step_sim {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    {P : ℕ → List Bool → Prop} (hP : ∀ n ctPQ, kemPQ.ctSpace n ctPQ = true → P n ctPQ)
    (hBind : ContextBindsTradCT P ctx)
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT : List Bool} {b : ZMod (F.order d)} (hb : b ≠ 0)
    (ctChal? : Option (List Bool)) (req : HybridROMOp × List Bool)
    (table : List HybridROMSimEntry)
    (hvalid : ∀ e ∈ table, ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e) :
    (ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
        pkPQ skPQ pkT ctChal? req table).run
        fun q => pure (encodedDDHFunctionOracle F E d b q.2))).map
        (fun (r, t') => (r, simTableToCache F E d b t')) =
      hybridROMOracleHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT b ctChal? req
        (simTableToCache F E d b table) := by
  cases req with | mk op w =>
  cases op with
  | kdf =>
    simpa only [hybridROMSimHandler, hybridROMOracleHandler, routeHybridROMQuery,
      ProbOracleComp.runWith_query] using eval_run_romSimLookup_map_cache F E d b (outLen n) w
        (romKdfSelect w) (fun k => ⟨false, w, [], [], k⟩) table
        (fun e he => eval_run_romKdfSelect w (hvalid e he)) (fun _ => rfl) (fun _ => rfl)
  | decaps =>
    dsimp only [hybridROMSimHandler, hybridROMOracleHandler, routeHybridROMQuery]
    by_cases hbad : (ctChal? == some w || !(isCanonicalHybridCT w &&
        kemPQ.ctSpace n (decHybridCiphertext.decode w).pq &&
        F.isElem (d, (decHybridCiphertext.decode w).trad))) = true
    · simp only [hbad, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure,
        ProbOracleComp.runWith_pure, PMF.pure_map]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨_, _, hsp, hElem⟩ := hybrid_valid_of_not_bad hbad
      obtain ⟨U, hUenc⟩ := (F.isElem_eq_true_iff d _).mp hElem
      have hdecU : F.decode d (decHybridCiphertext.decode w).trad = some U := by
        rw [← hUenc, F.decode_encode]
      cases hdec : kemPQ.decaps n skPQ (decHybridCiphertext.decode w).pq with
      | none => simp
      | some ssPQ =>
        simp only [hdecU, Option.bind_some]
        by_cases hzero : ((decHybridCiphertext.decode w).trad == F.encode d 0) = true
        · have hU0 : U = 0 := F.encode_injective d (hUenc.trans (beq_iff_eq.mp hzero))
          subst hU0; simp only [hzero, ↓reduceIte, helem_eq d 0, smul_zero]
          cases hz : E.toSharedSecret d 0 with
          | none => simp
          | some z₀ =>
            exact map_post_romSimLookup (eval_run_romSimLookup_map_cache F E d b (outLen n)
              (encKDFInput ⟨ssPQ, z₀, ctx ⟨n, (decHybridCiphertext.decode w).pq,
                (decHybridCiphertext.decode w).trad, pkPQ, pkT⟩⟩)
              (romKdfSelect _) (fun k => ⟨false, _, [], [], k⟩) table
              (fun e he => eval_run_romKdfSelect _ (hvalid e he)) (fun _ => rfl) (fun _ => rfl))
        · have hUnz : U ≠ 0 := fun h0 => hzero (by rw [← hUenc, h0, beq_self_eq_true])
          obtain ⟨ssT, hssT⟩ := Option.isSome_iff_exists.mp
            (hNonzero d _ (smul_ne_zero hb hUnz))
          simp only [hzero, Bool.false_eq_true, ↓reduceIte, hssT]
          rw [← hUenc]
          exact map_post_romSimLookup (eval_run_romSimLookup_map_cache F E d b (outLen n)
            (encKDFInput ⟨ssPQ, ssT, ctx ⟨n, (decHybridCiphertext.decode w).pq, F.encode d U,
              pkPQ, pkT⟩⟩)
            (romDecapsSelect ssPQ (F.encode d U)
              (ctx ⟨n, (decHybridCiphertext.decode w).pq, F.encode d U, pkPQ, pkT⟩))
            (fun k => ⟨true, ssPQ, F.encode d U,
              ctx ⟨n, (decHybridCiphertext.decode w).pq, F.encode d U, pkPQ, pkT⟩, k⟩) table
            (fun e he => eval_run_romDecapsSelect hP hBind hsp hssT (hvalid e he))
            (fun _ => rfl) (fun _ => by simp [simEntryKey, F.decode_encode, hssT]))

/-- Rewrite the closed `run` of `romSimRun` into `ProbOracleComp.runWith` over the evaluated
handler PMF. -/
theorem eval_romSimRun_eq_runWith {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT : List Bool} {b : ZMod (F.order d)}
    (ctChal? : Option (List Bool)) {α : Type}
    (prog : FunctionOracleComp HybridROMOp α) (table₀ : List HybridROMSimEntry) :
    ProbComp.eval ((romSimRun F elemToSS kemPQ ctx outLen n d pkPQ skPQ pkT ctChal? prog table₀).run
        fun q => pure (encodedDDHFunctionOracle F E d b q.2)) =
      ProbOracleComp.runWith
        (fun req t => ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
          pkPQ skPQ pkT ctChal? req t).run
          fun q => pure (encodedDDHFunctionOracle F E d b q.2)))
        prog table₀ := by
  unfold romSimRun
  rw [ProbOracleComp.eval_run_eq_evalWith, ProbOracleComp.evalWith_run_interpret]
  simp_rw [← ProbOracleComp.eval_run_eq_evalWith]
  rfl

/-- Exact distributional equivalence between running an interactive ROM adversary under
`romSimRun` (evaluated against `encodedDDHFunctionOracle F E d b`) and running it under
the lazy KDF random oracle `hybridROMOracleHandler`, mapped via `simTableToCache`. -/
theorem run_romSim_map_cache {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    {P : ℕ → List Bool → Prop} (hP : ∀ n ctPQ, kemPQ.ctSpace n ctPQ = true → P n ctPQ)
    (hBind : ContextBindsTradCT P ctx)
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT : List Bool} {b : ZMod (F.order d)} (hb : b ≠ 0)
    (ctChal? : Option (List Bool)) {α : Type}
    (prog : FunctionOracleComp HybridROMOp α) (table₀ : List HybridROMSimEntry)
    (hvalid : ∀ e ∈ table₀, ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e) :
    (ProbComp.eval ((romSimRun F elemToSS kemPQ ctx outLen n d pkPQ skPQ pkT ctChal? prog
        table₀).run fun q => pure (encodedDDHFunctionOracle F E d b q.2))).map
        (fun (a, t') => (a, simTableToCache F E d b t')) =
      ProbOracleComp.runWith
        (hybridROMOracleHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT b ctChal?)
        prog (simTableToCache F E d b table₀) := by
  rw [eval_romSimRun_eq_runWith]
  exact ProbOracleComp.runWith_map_state_of_invariant _ _
    (simTableToCache F E d b)
    (fun t => ∀ e ∈ t, ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e)
    (fun req t ht a t' hmem =>
      hybridROMSimHandler_preserves_valid hNonzero hb ctChal? req t ht (a, t') hmem)
    (fun req t ht => hybridROMSimHandler_step_sim helem_eq hNonzero hP hBind hb ctChal? req t ht)
    prog table₀ hvalid

/-! ### Section 2: Shared Bad-Event Decomposition, Extraction, and Phase-1 Bounds -/

/-- Every step of `hybridROMSimHandler` increases the table length by at most `1`. -/
private theorem hybridROMSimHandler_length_step {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT : List Bool} {b : ZMod (F.order d)}
    (ctChal? : Option (List Bool)) (req : HybridROMOp × List Bool)
    (t : List HybridROMSimEntry) (r : List Bool) (t' : List HybridROMSimEntry)
    (hmem : (r, t') ∈ (ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
      pkPQ skPQ pkT ctChal? req t).run
      fun q => pure (encodedDDHFunctionOracle F E d b q.2))).support) :
    t'.length ≤ t.length + 1 := by
  rcases hybridROMSimHandler_table_cases
      (OracleComp.mem_support_of_mem_support_evalWith
        (ProbOracleComp.eval_run_eq_evalWith _ _ ▸ hmem)) with
    heq | ⟨_, _, ⟨_, heq⟩ | ⟨_, _, _, _, _, _, _, ⟨_, _, _, heq⟩ | ⟨_, heq⟩⟩⟩ <;>
  · dsimp only at heq
    simp [heq]

/-- Every new `.decaps` entry added during Phase 2 comes from a valid non-challenge ciphertext. -/
theorem hybridROMSimHandler_phase2_entry {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT : List Bool} {b : ZMod (F.order d)}
    (ctChal? : Option (List Bool)) (t₀ : List HybridROMSimEntry)
    (req : HybridROMOp × List Bool) (t : List HybridROMSimEntry)
    (ht : ∀ e ∈ t, e ∈ t₀ ∨ (e.isDecaps = true →
      ∃ ctPQ, kemPQ.ctSpace n ctPQ = true ∧ kemPQ.decaps n skPQ ctPQ = some e.wordA ∧
        e.wordC = ctx ⟨n, ctPQ, e.wordB, pkPQ, pkT⟩ ∧
        ctChal? ≠ some (encHybridCiphertext ⟨ctPQ, e.wordB⟩)))
    (r : List Bool) (t' : List HybridROMSimEntry)
    (hmem : (r, t') ∈ (ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
      pkPQ skPQ pkT ctChal? req t).run
      fun q => pure (encodedDDHFunctionOracle F E d b q.2))).support) :
    ∀ e ∈ t', e ∈ t₀ ∨ (e.isDecaps = true →
      ∃ ctPQ, kemPQ.ctSpace n ctPQ = true ∧ kemPQ.decaps n skPQ ctPQ = some e.wordA ∧
        e.wordC = ctx ⟨n, ctPQ, e.wordB, pkPQ, pkT⟩ ∧
        ctChal? ≠ some (encHybridCiphertext ⟨ctPQ, e.wordB⟩)) := by
  rcases hybridROMSimHandler_table_cases
      (OracleComp.mem_support_of_mem_support_evalWith
        (ProbOracleComp.eval_run_eq_evalWith _ _ ▸ hmem)) with
    heq | ⟨_, _, hcase⟩
  · dsimp only at heq
    exact heq ▸ ht
  · rcases hcase with ⟨_, heq⟩ | ⟨_, hne, hcan, hsp, _, ssPQ, hdec, ⟨_, _, _, heq⟩ | ⟨_, heq⟩⟩
    · dsimp only at heq
      intro e he
      rcases List.mem_cons.mp (heq ▸ he) with rfl | hm
      · exact Or.inr fun h => nomatch h
      · exact ht e hm
    · dsimp only at heq
      intro e he
      rcases List.mem_cons.mp (heq ▸ he) with rfl | hm
      · exact Or.inr fun h => nomatch h
      · exact ht e hm
    · dsimp only at heq
      intro e he
      rcases List.mem_cons.mp (heq ▸ he) with rfl | hm
      · refine Or.inr fun _ => ⟨(decHybridCiphertext.decode req.2).pq, hsp, hdec, rfl, ?_⟩
        have hcanon : encHybridCiphertext (decHybridCiphertext.decode req.2) = req.2 :=
          beq_iff_eq.mp hcan
        simpa only [HybridCiphertext.mk, hcanon] using hne
      · exact ht e hm

/-- Three-way case split on a challenge-query hit in `simTableToCache F E d b t₂`: either a `.kdf`
entry exposes `ssTStar`, or a Phase-1 `.decaps` entry guessed `ctTStar`, or a new Phase-2
`.decaps` entry produced a distinct PQ ciphertext colliding on `ssPQStar`. -/
theorem romSim_phase2_hit_cases {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {kemPQ : WordKEM} {ctx : ContextInput → List Bool}
    {P : ℕ → List Bool → Prop} (hP : ∀ n ctPQ, kemPQ.ctSpace n ctPQ = true → P n ctPQ)
    (hBind : ContextBindsTradCT P ctx)
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT ctPQStar ssPQStar ctTStar ssTStar : List Bool}
    {b : ZMod (F.order d)} (hctPQStar : P n ctPQStar)
    {t₁ t₂ : List HybridROMSimEntry}
    (hval2 : ∀ e ∈ t₂, ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e)
    (hph2 : ∀ e ∈ t₂, e ∈ t₁ ∨ (e.isDecaps = true →
      ∃ ctPQ, kemPQ.ctSpace n ctPQ = true ∧ kemPQ.decaps n skPQ ctPQ = some e.wordA ∧
        e.wordC = ctx ⟨n, ctPQ, e.wordB, pkPQ, pkT⟩ ∧
        some (encHybridCiphertext ⟨ctPQStar, ctTStar⟩) ≠
          some (encHybridCiphertext ⟨ctPQ, e.wordB⟩)))
    (hhit : simTableToCache F E d b t₂
      (encKDFInput ⟨ssPQStar, ssTStar, ctx ⟨n, ctPQStar, ctTStar, pkPQ, pkT⟩⟩) ≠ none) :
    (∃ e ∈ t₂, e.isDecaps = false ∧ ∃ x : KDFInput, e.wordA = encKDFInput x ∧ x.ss₂ = ssTStar) ∨
    (∃ e ∈ t₁, e.wordB = ctTStar) ∨
    (∃ e ∈ t₂, e ∉ t₁ ∧ e.isDecaps = true ∧ e.wordA = ssPQStar ∧ e.wordB = ctTStar ∧
      ∃ ctPQ', kemPQ.ctSpace n ctPQ' = true ∧ kemPQ.decaps n skPQ ctPQ' = some ssPQStar ∧
        ctx ⟨n, ctPQ', ctTStar, pkPQ, pkT⟩ = ctx ⟨n, ctPQStar, ctTStar, pkPQ, pkT⟩ ∧
        ctPQ' ≠ ctPQStar) := by
  obtain ⟨e, hemem, hekey⟩ := simTableToCache_ne_none_iff.mp hhit
  cases hedec : e.isDecaps
  · simp only [simEntryKey, hedec, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hekey
    exact Or.inl ⟨e, hemem, hedec, _, hekey, rfl⟩
  · obtain ⟨_, ⟨ctPQe, hspe, _, hctxe⟩⟩ := hval2 e hemem hedec
    simp only [simEntryKey, hedec, ↓reduceIte, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at hekey
    obtain ⟨_, _, _, _, hencEq⟩ := hekey
    have hKDF := encKDFInput.injective hencEq
    have hAeq : e.wordA = ssPQStar := congrArg KDFInput.ss₁ hKDF
    have hCeq : e.wordC = ctx ⟨n, ctPQStar, ctTStar, pkPQ, pkT⟩ := congrArg KDFInput.ctx hKDF
    have hBeq : e.wordB = ctTStar := hBind n pkPQ pkT ctPQe ctPQStar e.wordB ctTStar
      (hP n ctPQe hspe) hctPQStar (hctxe.symm.trans hCeq)
    by_cases hm1 : e ∈ t₁
    · exact Or.inr (Or.inl ⟨e, hm1, hBeq⟩)
    · rcases hph2 e hemem with hmem1 | hnew
      · exact absurd hmem1 hm1
      · obtain ⟨ctPQ', hsp', hdec', hctx', hneq⟩ := hnew hedec
        have hctne : ctPQ' ≠ ctPQStar := fun h => hneq (by rw [h, hBeq])
        exact Or.inr (Or.inr ⟨e, hemem, hm1, hedec, hAeq, hBeq, ctPQ', hsp',
          hAeq ▸ hdec', (hBeq ▸ hctx').symm.trans hCeq, hctne⟩)

/-- Whenever `table` contains a `.kdf` entry whose decoded `ss₂` equals `ssTStar`,
`extractEncodedDHWord` wins `encodedGapDHWordGame` deterministically. -/
theorem eval_extractEncodedDHWord_of_mem {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {d : F.Desc} {a b : ZMod (F.order d)} {ssTStar : List Bool}
    (hss : E.toSharedSecret d ((a * b) • F.generator d) = some ssTStar)
    {table : List HybridROMSimEntry}
    (hmem : ∃ e ∈ table, e.isDecaps = false ∧ ∃ x : KDFInput,
      e.wordA = encKDFInput x ∧ x.ss₂ = ssTStar) :
    (ProbComp.eval ((extractEncodedDHWord (F.encode d (a • F.generator d)) table).run
      fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
      (fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)) =
    PMF.pure true := by
  have hba : b • (a • F.generator d) = (a * b) • F.generator d := by rw [smul_smul, mul_comm]
  have hpred : ∀ e : HybridROMSimEntry,
      ProbComp.eval ((extractEncodedDHSelect (F.encode d (a • F.generator d)) e).run
        fun req => pure (encodedDDHFunctionOracle F E d b req.2)) =
      PMF.pure (if (!e.isDecaps && match decKDFInputWord e.wordA with
        | some x => decide (E.toSharedSecret d ((a * b) • F.generator d) = some x.ss₂)
        | none => false) then
          some (match decKDFInputWord e.wordA with | some x => x.ss₂ | none => [])
        else none) := by
    intro e
    cases hdec : e.isDecaps
    · simp only [extractEncodedDHSelect, hdec, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.true_and]
      cases hd : decKDFInputWord e.wordA with
      | none => simp
      | some x =>
        simp only [ProbOracleComp.run_map, run_queryDDHWord_encoded, encodedDDHOraclePred_encode,
          hba, map_pure, ProbComp.eval_pure]
    · simp [extractEncodedDHSelect, hdec]
  have hrun := ProbOracleComp.eval_run_findSomeM?_eq_find? _
    (extractEncodedDHSelect (F.encode d (a • F.generator d))) _ _ table (fun e _ => hpred e)
  simp only [extractEncodedDHWord, ProbOracleComp.run_map, ProbComp.eval_map, hrun,
    PMF.pure_map]
  obtain ⟨e, hemem, hedec, x, hew, hxss⟩ := hmem
  have hex : ∃ e ∈ table, (!e.isDecaps && match decKDFInputWord e.wordA with
      | some x => decide (E.toSharedSecret d ((a * b) • F.generator d) = some x.ss₂)
      | none => false) = true :=
    ⟨e, hemem, by simp only [hedec, hew, decKDFInputWord_enc, hxss, hss, decide_true,
      Bool.not_false, Bool.and_self]⟩
  obtain ⟨e', he'find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have he'p := List.find?_some he'find
  simp only [he'find, Option.map_some, Option.getD_some]
  cases hd' : decKDFInputWord e'.wordA with
  | none => simp [hd'] at he'p
  | some x' => simp only [hd', Bool.and_eq_true, decide_eq_true_eq] at he'p; simp [he'p.2]

/-- Averaging the Phase-1 table collision event over uniform `a : ZMod (F.order d)` and `kemPQ`
yields at most `q₁ / F.order d` whenever Phase 1 makes at most `q₁` queries. -/
theorem phase1_hit_avg_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (b : ZMod (F.order d)) {q₁ : ℕ}
    (hQ₁ : ∀ kPQ ∈ (ProbComp.eval (kemPQ.keyGen n)).support,
      (A.phase1 ⟨n, d, kPQ.1, F.encode d (b • F.generator d)⟩).IsQueryBounded q₁) :
    Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (ProbComp.eval (kemPQ.keyGen n)).bind fun kPQ =>
      (ProbComp.eval (kemPQ.encaps n kPQ.1)).bind fun _ =>
      (ProbOracleComp.runWith
        (fun req t => ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
          kPQ.1 kPQ.2 (F.encode d (b • F.generator d)) none req t).run
          fun q => pure (encodedDDHFunctionOracle F E d b q.2)))
        (A.phase1 ⟨n, d, kPQ.1, F.encode d (b • F.generator d)⟩) []).map
        fun (_, t₁) => decide (∃ e ∈ t₁, e.wordB = F.encode d (a • F.generator d))) ≤
      (q₁ : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ := by
  have hfixed (table₁ : List HybridROMSimEntry) :
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun a =>
        decide (∃ e ∈ table₁, e.wordB = F.encode d (a • F.generator d))) true ≤
        (table₁.length : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
    have hemb : Function.Injective (fun a : ZMod (F.order d) => F.encode d (a • F.generator d)) :=
      (F.encode_injective d).comp (F.toPrimeOrderGroupFamily.smul_generator_bijective d).1
    have hμ : ∀ q : List Bool,
        ((PMF.uniformOfFintype (ZMod (F.order d))).map
          (fun a => F.encode d (a • F.generator d))) q ≤ (F.order d : ℝ≥0∞)⁻¹ :=
      RandomOracle.map_comp_apply_le_of_injective (g := id) (emb := fun a =>
          F.encode d (a • F.generator d)) hemb fun a => by
        simp [PMF.uniformOfFintype_apply, ZMod.card]
    have hbound := RandomOracle.toOuterMeasure_exists_mem_fst_eq_le hμ
      (table₁.map fun e => (e.wordB, ()))
    rw [Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator] at hbound
    rw [PMF.map_apply]
    simp only [List.length_map, List.mem_map, exists_exists_and_eq_and] at hbound
    refine le_trans (le_of_eq (tsum_congr fun a => ?_)) hbound
    by_cases ha : ∃ e ∈ table₁, e.wordB = F.encode d (a • F.generator d) <;>
      simp [Set.indicator, ha]
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_mul,
    ENNReal.coe_inv (by exact_mod_cast (F.prime_order d).ne_zero), ENNReal.coe_natCast,
    ENNReal.coe_natCast, PMF.bind_comm]
  refine Probability.PMF.bind_apply_le_on_support _ fun kPQ hk => ?_
  simp only [PMF.bind_const, PMF.map]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_le_on_support _ fun x hx => ?_
  have hlen : x.2.length ≤ q₁ := by
    have hinv := (hQ₁ kPQ hk).run_interpret_invariant
      (fun req t => ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
        kPQ.1 kPQ.2 (F.encode d (b • F.generator d)) none req t).run
        fun q => pure (encodedDDHFunctionOracle F E d b q.2)))
      (fun rem t => t.length + rem ≤ q₁) (fun _ _ h => by omega)
      (fun _ req t ht r t' hm => by
        have h1 := hybridROMSimHandler_length_step none req t r t' hm; omega)
      (s := []) (by simp) x.1 x.2
      (by simpa only [ProbOracleComp.runWith_eq_run_interpret] using hx)
    omega
  exact (hfixed x.2).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) zero_le)

/-- Extract a polynomially bounded Phase-1 query schedule `Q₁ : ℕ → ℕ` from `A.IsPPT`,
`kemPQ.Efficient`, and a polynomial group-description length bound. -/
theorem exists_phase1_queryBound {F : DecodablePrimeOrderGroupFamily}
    {kemPQ : WordKEM} {setup : ℕ → PMF F.Desc}
    {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily}
    (hA : A.IsPPT) (hEffPQ : kemPQ.Efficient)
    (hDescBound : ∃ descBound : ℕ → ℕ, PolynomiallyBounded descBound ∧
      ∀ n d, d ∈ (setup n).support → (F.encDesc d).length ≤ descBound n) :
    ∃ Q₁ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧
      ∀ n d, d ∈ (setup n).support →
        ∀ kPQ, kPQ ∈ (ProbComp.eval (kemPQ.keyGen n)).support →
          ∀ b : ZMod (F.order d),
            (A.phase1 ⟨n, d, kPQ.1, F.encode d (b • F.generator d)⟩).IsQueryBounded (Q₁ n) := by
  obtain ⟨descBound, hDescPoly, hDescLe⟩ := hDescBound
  obtain ⟨cpk, dpk, hpkBound⟩ := hEffPQ.keyGen_ppt.length_le
  obtain ⟨ce, ke, heBound⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  let maxLen : ℕ → ℕ := fun n =>
    2 * n + 4 * descBound n + 4 * (cpk * (n + 1) ^ dpk) +
      4 * (ce * (descBound n + 1) ^ ke) + 12
  have hmaxPoly : PolynomiallyBounded maxLen := by
    unfold maxLen
    have h1 : PolynomiallyBounded (fun n => descBound n + 1) := by fun_prop
    have h2 : PolynomiallyBounded (fun n => (descBound n + 1) ^ ke) :=
      PolynomiallyBounded.pow h1 ke
    fun_prop
  obtain ⟨Q₁, _, hQ₁Poly, hQ₁⟩ := hA.phase1.exists_computable_queryBound
    HybridROMPhase1Input.secParam hmaxPoly
  refine ⟨Q₁, hQ₁Poly, fun n d hd kPQ hkPQ b => (hQ₁ _ ?_).1⟩
  have h1 : (F.encDesc d).length ≤ descBound n := hDescLe n d hd
  have h2 : kPQ.1.length ≤ cpk * (n + 1) ^ dpk := by
    have hk := hpkBound n kPQ hkPQ
    have hle : kPQ.1.length ≤ (encProd encBits encBits kPQ).length := by enc_len
    exact hle.trans (by simpa only [encUnary_apply, List.length_replicate] using hk)
  have h3 : (F.encode d (b • F.generator d)).length ≤ ce * (descBound n + 1) ^ ke :=
    (heBound d _).trans
      (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) ke))
  enc_len [encHybridROMPhase1Input_apply, maxLen]

/-- Rewrite `hybridROMToEncodedGapDH` evaluated at fixed `(d, a, b)` into the `runWith` form. -/
theorem eval_hybridROMToEncodedGapDH_eq_runWith {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (a b : ZMod (F.order d)) :
    (ProbComp.eval ((hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A
      ⟨n, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
      fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
      (fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)) =
    (ProbComp.eval (kemPQ.keyGen n)).bind fun kPQ =>
    (ProbComp.eval (kemPQ.encaps n kPQ.1)).bind fun ePQ =>
    let pkT := F.encode d (b • F.generator d)
    let ctTStar := F.encode d (a • F.generator d)
    (ProbOracleComp.runWith
      (fun req t => ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
        kPQ.1 kPQ.2 pkT none req t).run
        fun q => pure (encodedDDHFunctionOracle F E d b q.2)))
      (A.phase1 ⟨n, d, kPQ.1, pkT⟩) []).bind fun (stA, t₁) =>
    (BitString.uniformList (outLen n)).bind fun kStar =>
    (ProbOracleComp.runWith
      (fun req t => ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
        kPQ.1 kPQ.2 pkT (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)) req t).run
        fun q => pure (encodedDDHFunctionOracle F E d b q.2)))
      (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) t₁).bind fun (_, t₂) =>
    (ProbComp.eval ((extractEncodedDHWord ctTStar t₂).run
      fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
      fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess) := by
  simp only [hybridROMToEncodedGapDH, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kPQ _ => ?_
  rw [eval_romSimRun_eq_runWith, PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ePQ _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun (stA, t₁) _ => ?_
  simp only [BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kStar _ => ?_
  rw [eval_romSimRun_eq_runWith]

/-! ### Section 3: UG Traditional-Leg ROM IND-CCA2 Theorem -/

private theorem ug_pointwise_bad_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} (outLen : ℕ → ℕ)
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    (hWF : kemPQ.WellFormed) (hBind : ContextBindsBothCT kemPQ ctx)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (a : ZMod (F.order d)) {b : ZMod (F.order d)} (hb : b ≠ 0)
    {kPQ : List Bool × List Bool} (hkPQ : kPQ ∈ (ProbComp.eval (kemPQ.keyGen n)).support)
    {ePQ : List Bool × List Bool} (hePQ : ePQ ∈ (ProbComp.eval (kemPQ.encaps n kPQ.1)).support) :
    let pkT := F.encode d (b • F.generator d)
    let ctTStar := F.encode d (a • F.generator d)
    let simO (ctChal? : Option (List Bool)) :=
      fun req t => ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
        kPQ.1 kPQ.2 pkT ctChal? req t).run
        fun q => pure (encodedDDHFunctionOracle F E d b q.2))
    (match E.toSharedSecret d ((a * b) • F.generator d) with
    | none => PMF.pure false
    | some ssTStar =>
      let qStar := encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, kPQ.1, pkT⟩⟩
      (BitString.uniformList (outLen n)).bind fun kStar =>
      (ProbOracleComp.runWith
        (hybridROMOracleHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b none)
        (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (fun _ => none)).bind fun (stA, c₁) =>
      (ProbOracleComp.runWith
        (hybridROMOracleHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b
          (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) c₁).map
        fun ((_ : Bool), (c₂ : RandomOracle.Cache fun _ : List Bool => List Bool)) =>
          decide (c₂ qStar ≠ none)) true ≤
    ((ProbOracleComp.runWith (simO none) (A.phase1 ⟨n, d, kPQ.1, pkT⟩) []).bind fun (stA, t₁) =>
      (BitString.uniformList (outLen n)).bind fun kStar =>
      (ProbOracleComp.runWith (simO (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) t₁).bind fun (_, t₂) =>
      (ProbComp.eval ((extractEncodedDHWord ctTStar t₂).run
        fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
        fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)) true +
    ((ProbOracleComp.runWith (simO none) (A.phase1 ⟨n, d, kPQ.1, pkT⟩) []).map
      fun (_, t₁) => decide (∃ e ∈ t₁, e.wordB = ctTStar)) true := by
  intro pkT ctTStar simO
  cases hss : E.toSharedSecret d ((a * b) • F.generator d) with
  | none => simp
  | some ssTStar =>
    dsimp only
    have hctLen : ePQ.2.length = kemPQ.ctLen n :=
      (hWF.encaps_length n kPQ.1 ePQ (hWF.pk_length n kPQ hkPQ) hePQ).2
    rw [← simTableToCache_nil F E d b,
      ← run_romSim_map_cache helem_eq hNonzero hWF.ctSpace_length hBind.bindsTradCT hb none _ []
        (by simp),
      eval_romSimRun_eq_runWith]
    simp only [PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm, PMF.map]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun x hx => ?_
    have hval1 : ∀ e ∈ x.2, ValidROMSimEntry F E kemPQ ctx n d kPQ.1 kPQ.2 pkT b e :=
      ProbOracleComp.runWith_invariant (simO none) _
        (fun req t ht r t' hm => hybridROMSimHandler_preserves_valid hNonzero hb none req t ht
          (r, t') hm) _ [] (by simp) x.1 x.2 hx
    dsimp only [Function.comp_apply]
    rw [← PMF.bind_const (BitString.uniformList (outLen n))
      (PMF.pure (decide (∃ e ∈ x.2, e.wordB = ctTStar)))]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun kStar _ => ?_
    rw [← run_romSim_map_cache helem_eq hNonzero hWF.ctSpace_length hBind.bindsTradCT hb _ _ x.2
        hval1,
      eval_romSimRun_eq_runWith]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [← PMF.bind_const
      (ProbOracleComp.runWith (simO (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, x.1, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) x.2)
      (PMF.pure (decide (∃ e ∈ x.2, e.wordB = ctTStar)))]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun y hy => ?_
    by_cases hhit : simTableToCache F E d b y.2
        (encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, kPQ.1, pkT⟩⟩) ≠ none
    · have hval2 : ∀ e ∈ y.2, ValidROMSimEntry F E kemPQ ctx n d kPQ.1 kPQ.2 pkT b e :=
        ProbOracleComp.runWith_invariant (simO _) _
          (fun req t ht r t' hm => hybridROMSimHandler_preserves_valid hNonzero hb _ req t ht
            (r, t') hm) _ x.2 hval1 y.1 y.2 hy
      have hph2 := ProbOracleComp.runWith_invariant (simO _) _
        (fun req t ht r t' hm => hybridROMSimHandler_phase2_entry _ x.2 req t ht r t' hm)
        _ x.2 (fun _ hm => Or.inl hm) y.1 y.2 hy
      rcases romSim_phase2_hit_cases hWF.ctSpace_length hBind.bindsTradCT hctLen hval2 hph2
          hhit with
        hKdf | hP1 | ⟨_, _, _, _, _, _, ctPQ', hsp', _, hctx', hne⟩
      · have hext := congrArg (· true) (eval_extractEncodedDHWord_of_mem hss hKdf)
        simp only [PMF.map, Function.comp_def, hss, PMF.pure_apply_self] at hext
        rw [hext]
        exact le_add_of_le_left (PMF.coe_le_one _ _)
      · simp only [hP1, decide_true, PMF.pure_apply_self]
        exact le_add_of_le_right (PMF.coe_le_one _ _)
      · exact absurd (hBind n kPQ.1 pkT ctPQ' ePQ.2 ctTStar ctTStar
          (hWF.ctSpace_length n ctPQ' hsp') hctLen hctx').1 hne
    · simp only [hhit, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

private theorem ug_fixed_db_bad_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    (hWF : kemPQ.WellFormed) (hBind : ContextBindsBothCT kemPQ ctx)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) {b : ZMod (F.order d)} (hb : b ≠ 0) {q₁ : ℕ}
    (hQ₁ : ∀ kPQ ∈ (ProbComp.eval (kemPQ.keyGen n)).support,
      (A.phase1 ⟨n, d, kPQ.1, F.encode d (b • F.generator d)⟩).IsQueryBounded q₁) :
    Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        hybridROMBadAt F E kemPQ ctx outLen A n d a b) ≤
      Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (ProbComp.eval ((hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A
          ⟨n, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
          fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
          fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)) +
      (q₁ : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_mul, Game.coe_succProbability_ennreal,
    Game.coe_succProbability_ennreal, ENNReal.coe_inv (by exact_mod_cast (F.prime_order d).ne_zero),
    ENNReal.coe_natCast, ENNReal.coe_natCast]
  have hComb := Probability.PMF.bind_apply_le_add_on_support
    (PMF.uniformOfFintype (ZMod (F.order d))) true fun a _ =>
    Probability.PMF.bind_apply_le_add_on_support (ProbComp.eval (kemPQ.keyGen n)) true
      fun kPQ hkPQ =>
    Probability.PMF.bind_apply_le_add_on_support (ProbComp.eval (kemPQ.encaps n kPQ.1)) true
      fun ePQ hePQ =>
      ug_pointwise_bad_le outLen helem_eq hNonzero hWF hBind A n d a hb hkPQ hePQ
  have hPh1 := ENNReal.coe_le_coe.mpr
    (phase1_hit_avg_le (E := E) (elemToSS := elemToSS) (ctx := ctx) (outLen := outLen) A n d b hQ₁)
  rw [Game.coe_succProbability_ennreal, ENNReal.coe_mul,
    ENNReal.coe_inv (by exact_mod_cast (F.prime_order d).ne_zero), ENNReal.coe_natCast,
    ENNReal.coe_natCast] at hPh1
  refine hComb.trans (add_le_add ?_ hPh1)
  exact le_of_eq <| congrArg (· true) <|
    Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
      (eval_hybridROMToEncodedGapDH_eq_runWith A n d a b).symm

/-- **Traditional-leg pre+post-challenge ROM IND-CCA2 security for UG**
([ConnollyBarnesGrubbs2026], Sections 5.3 and 6.2.1, and PR `#130` Sections 6.1.3 and 6.4.1):
whenever `F` and `E` satisfy `EncodedGapDH F E setup` (with efficiently computable `elemToSS`
defined on non-identity elements and polynomial description-length support bound `hDescBound`) and
`kemPQ` is efficient and well-formed, the universal nominal-group hybrid combiner using
`qsfWordContext label` achieves full pre- and post-challenge `HybridROMINDCCA2` security — with no
`C2PRI` or binding assumption on `kemPQ`.

Formal-setting notes: classical lazy ROM (not QROM), prime-order `DecodablePrimeOrderGroupFamily`,
`F.sampleExp` approximate scalars (within `1 / 2 ^ n` of uniform on `ZMod (F.order d)`, including
`0`), arbitrary `setup` with explicit `hDescBound` (avoiding a PPT `setupProb` assumption),
expanded `(pk, sk)` keys, framed bit-string encodings, infallible closed `kemPQ` (where
`hWF : kemPQ.WellFormed` fixes `kemPQ`'s shared-secret length to `n` bits, matching `INDCCA2.lean`
and `CKINDCCA2.lean`), `PMF.pure false` when `E.toSharedSecret = none`, two-experiment advantage
(`Adv_CCA' = 2 * Adv_CCA`), unbundled correctness/efficiency, and no bridge to `Frameworks.lean`. -/
theorem EncodedGapDH.ugROMINDCCA2 {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc}
    (hEGDH : EncodedGapDH F E setup)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    (hDescBound : ∃ descBound : ℕ → ℕ, PolynomiallyBounded descBound ∧
      ∀ n d, d ∈ (setup n).support → (F.encDesc d).length ≤ descBound n)
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient) (hWF : kemPQ.WellFormed)
    (label : ℕ → List Bool) (hlabel : ComputableInPolyTime label encUnary encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    HybridROMINDCCA2 F E setup kemPQ (qsfWordContext label) outLen := by
  have hctx : ComputableInPolyTime (qsfWordContext label) encContextInput encBits := by
    realize_ppt [qsfWordContext]
  intro A hA
  obtain ⟨Q₁, hQ₁Poly, hQ₁⟩ := exists_phase1_queryBound hA hEffPQ hDescBound
  have hRed := hEGDH (hybridROMToEncodedGapDH F elemToSS kemPQ (qsfWordContext label) outLen A)
    (isOraclePPTOn_hybridROMToEncodedGapDH helem hEffPQ hctx houtLen hA)
  have hInv := hEGDH.negligible_expected_inv_order helem helem_eq hNonzero
  let R := hybridROMToEncodedGapDH F elemToSS kemPQ (qsfWordContext label) outLen A
  have hle : ∀ n, Game.advantage
      (hybridROMCCA2RealGame F E setup kemPQ (qsfWordContext label) outLen A n)
      (hybridROMCCA2IdealGame F E setup kemPQ (qsfWordContext label) outLen A n) ≤
      Game.succProbability (encodedGapDHWordGame F E setup R n) +
      ((Q₁ n + 1 : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      4 / 2 ^ n := fun n => by
    have hpf : Game.succProbability (PMF.pure false) = 0 := by simp [Game.succProbability]
    have hBound := advantage_hybridROMCCA2_of_reduction_le
      (F := F) (E := E) (setup := setup) (elemToSS := elemToSS) (kemPQ := kemPQ)
      (ctx := qsfWordContext label) (outLen := outLen) A n (fun _ _ _ => PMF.pure false)
      (Q₁ n : ℝ≥0) fun d hd b hb => by
        simpa only [PMF.bind_const, hpf, add_zero] using
          ug_fixed_db_bad_le helem_eq hNonzero hWF (contextBindsBothCT_qsf kemPQ label) A n d hb
            fun kPQ hkPQ => hQ₁ n d hd kPQ hkPQ b
    simpa only [PMF.bind_const, hpf, add_zero, Nat.cast_add, Nat.cast_one] using hBound
  have hQ₁Add : PolynomiallyBounded (fun n => Q₁ n + 1) := by fun_prop
  negligible using hle

end Cslib.Crypto.Protocols.KEM.HybridCombiner
