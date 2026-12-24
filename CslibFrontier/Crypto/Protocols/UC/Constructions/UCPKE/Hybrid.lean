/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Defs
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# UC Public-Key Encryption: Hybrid Machine, Endpoints, and Profiles

This module defines the scheme companion predicates (`WordPKEScheme.validPair`,
`WordPKEScheme.Correct`, `WordPKEScheme.LeakagePPT`), the deferred
hybrid machine `hybridMachine E split`, its two exact zero-error lowered endpoint equalities, and
the simulator-independent real-world computational UC profile (`pkeSourceProfile`) for realizing
`fpke` (the `cslib-frontier` single-session, pull-port variant of plain
$\mathcal{F}_{\mathrm{pke}}$; see `CslibFrontier.Crypto.Protocols.UC.Functionality.PKE` for
observable differences from Canetti and Herzog 2011, Appendix B.2, Figure 14) with `pkeProtocol E`
under static corruptions ([Canetti2020], Section 7.2, p. 28:74).

`pkeSourceProfile` imposes no extra predicate on the adversary: every strict-PPT adversary `A` is
eligible. For each `(A, C)`, when the decryptor is corrupted (`(0 : Fin 2) ∈ C`, i.e., `C = {0}` or
`C = {0, 1}`), every strict-PPT environment `Z` is admitted unconditionally
(`eval_exec_pkeProtocol_of_mem` gives exact zero advantage without extra reply bounds). Both
`(0 : Fin 2) ∈ C` and `C = {1}` use `pkeProtocol`'s sealed-coin black-box port corruption model:
`pkeProtocol E` ignores `C`, seals `(pk, sk)` inside `RealPKEState` (`pending0` before `.deliver0`,
`keys` thereafter), and discards key-generation and encryption coins without exposing them on any
port. Thus a corrupted decryptor `0 ∈ C` only drives party `0`'s port interface via
`corruptRouter C` and neither learns `sk`/coins nor chooses `pk`, and a corrupted encryptor at
`C = {1}` only drives party `1`'s port interface without exposing encryption coins (while `fpke`
still masks and records its honest-key encryptions; strictly weaker than Canetti-Herzog Byzantine
corruption with coin exposure). When the decryptor is honest (`(0 : Fin 2) ∉ C`, i.e., `C = ∅` or
`C = {1}`), `pkeSourceProfile` restricts to strict-PPT testers `Z` satisfying purely source-side
`Computational.ExecCap` (`Computational.AdversaryCap` plus `Computational.ProtocolCap` on
`pkeProtocol E`, independent of `pkeSim E` and any proof-internal hybrid machine). No implication to
or from [Canetti2020]'s cumulative-import ITM runtime model (Definition 6) is claimed.

The UC emulation and `BoundedEmulation` theorems over `pkeSourceProfile` live in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Realize`, while the test module
`CslibFrontierTests.Crypto.UCPKEHybrid` checks concrete admission here.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordPKEScheme.validPair`,
  `Cslib.Crypto.Protocols.UC.WordPKEScheme.Correct`,
  `Cslib.Crypto.Protocols.UC.WordPKEScheme.LeakagePPT`: challenge-pair admissibility, supported
  decryption correctness, and leakage efficiency/consistency companions for `WordPKEScheme`.
* `Cslib.Crypto.Protocols.UC.pkeExecWire`: lowered word interface for absorbed UC PKE testers.
* `Cslib.Crypto.Protocols.UC.HybridReady0`, `Cslib.Crypto.Protocols.UC.HybridPKEState`,
  `Cslib.Crypto.Protocols.UC.hybridMachine`, `Cslib.Crypto.Protocols.UC.hybridOracle`: deferred
  hybrid protocol machine and its routed step oracle.
* `Cslib.Crypto.Protocols.UC.pkeSourceProfile`: simulator-independent real-world computational UC
  profile for `pkeProtocol E` (unrestricted for `0 ∈ C`; source-side `ExecCap` for `0 ∉ C`).

## Main results

* `Cslib.Crypto.Protocols.UC.wordPKEScheme_validPair`: equivalence of default
  `WordPKEScheme.validPair` and bit-length equality `m₀.length == m₁.length`.
* `Cslib.Crypto.Protocols.UC.eval_runWith_hybrid_zero_eq_real`,
  `Cslib.Crypto.Protocols.UC.eval_run_pkeProtocol_eq_runWith_hybrid_zero`: exact lowered endpoint
  equality between `pkeProtocol E` and `hybridOracle E 0` under `E.Correct`.
* `Cslib.Crypto.Protocols.UC.eval_runWith_hybrid_eq_ideal_of_queryBounded`,
  `Cslib.Crypto.Protocols.UC.eval_run_ideal_eq_runWith_hybrid_of_queryBounded`: exact lowered
  endpoint equality between `fpke` + `pkeSim E` and `hybridOracle E split` for `(0 : Fin 2) ∉ C`
  under a query bound `split`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*,
  J. Cryptol. 24(1):83–147, 2011 (full manuscript, Appendix B.2, Figure 14).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Scheme admissibility, correctness, and leakage predicates -/

/-- Challenge-pair admissibility induced by `(E.validMsg, E.dummy)`: both messages are valid and
share the same leakage representative `E.dummy`. -/
@[expose] def WordPKEScheme.validPair (E : WordPKEScheme) (n : ℕ) (_pk m₀ m₁ : List Bool) : Bool :=
  E.validMsg n m₀ && E.validMsg n m₁ && (E.dummy n m₀ == E.dummy n m₁)

/-- Equivalence of `({ keyGen, encrypt, decrypt } : WordPKEScheme).validPair` and bit-length
equality `m₀.length == m₁.length`. -/
theorem wordPKEScheme_validPair
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)} :
    ({ keyGen, encrypt, decrypt } : WordPKEScheme).validPair =
      fun _ _ m₀ m₁ => m₀.length == m₁.length := by
  funext _ _ m₀ m₁
  simp only [WordPKEScheme.validPair, Bool.true_and]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => by simpa using congrArg List.length h, fun h => by rw [h]⟩

/-- Perfect decryption correctness of `E` on all supported key pairs, valid messages, and supported
honest-key ciphertexts. -/
@[expose] def WordPKEScheme.Correct (E : WordPKEScheme) : Prop :=
  ∀ n, ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support,
    ∀ m, E.validMsg n m = true →
      ∀ c ∈ (ProbComp.eval (E.encrypt n keys.1 m)).support,
        E.decrypt n keys.2 c = some m

/-- Polynomial-time computability and self-consistency of a `WordPKEScheme`'s message validity
predicate `validMsg` and leakage representative `dummy`. -/
structure WordPKEScheme.LeakagePPT (E : WordPKEScheme) : Prop where
  /-- `E.validMsg` is computable in polynomial time on `(n, m)`. -/
  validMsg : ComputableInPolyTime (fun p : ℕ × List Bool => E.validMsg p.1 p.2)
    (encProd encUnary encBits) encBool
  /-- `E.dummy` is computable in polynomial time on `(n, m)`. -/
  dummy : ComputableInPolyTime (fun p : ℕ × List Bool => E.dummy p.1 p.2)
    (encProd encUnary encBits) encBits
  /-- `E.dummy` maps valid messages to valid messages. -/
  dummy_valid : ∀ n m, E.validMsg n m = true → E.validMsg n (E.dummy n m) = true
  /-- `E.dummy` is idempotent on valid messages. -/
  dummy_idem : ∀ n m, E.validMsg n m = true → E.dummy n (E.dummy n m) = E.dummy n m

/-- Every valid message `m` forms an admissible challenge pair `(m, E.dummy n m)` under
`E.validPair`. -/
theorem WordPKEScheme.validPair_dummy {E : WordPKEScheme} (hLeak : E.LeakagePPT)
    {n : ℕ} (pk : List Bool) {m : List Bool} (hm : E.validMsg n m = true) :
    E.validPair n pk m (E.dummy n m) = true := by
  simp only [WordPKEScheme.validPair, hm, hLeak.dummy_valid n m hm, hLeak.dummy_idem n m hm,
    beq_self_eq_true, Bool.and_self]

/-! ### Execution word interface and hybrid protocol machine -/

/-- Lowered word interface for the absorbed real execution (honest party ports plus routed real
network port). -/
abbrev pkeExecWire : WordInterface (execSpec 2 PKEInput PKEOutput
    (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) :=
  WordInterface.exec pkePartyPort pkeRealNetPort

/-- Ready decryptor output slot in `hybridMachine`. Carrying the queried ciphertext `c` in the
`plaintext` branch lets the `split = 0` simulation map directly to `RealReady0.decrypt c`. -/
inductive HybridReady0 : Type
  /-- Public key ready for retrieval via `.poll`. -/
  | publicKey (pk : List Bool)
  /-- Recorded ciphertext whose plaintext is read from `HybridPKEState.table` on `.poll`. -/
  | decryptTable (c : List Bool)
  /-- Unrecorded ciphertext `c` together with its delivered decryption result `m?`. -/
  | plaintext (c : List Bool) (m? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Private state of `hybridMachine E split`. -/
structure HybridPKEState : Type where
  /-- Generated key pair `(pk, sk)`, installed upon `.deliver0` of `.keyGen`. -/
  keys : Option (List Bool × List Bool) := none
  /-- Pending decryptor request awaiting `.deliver0`. -/
  pending0 : Option PKEPending0 := none
  /-- Delivered decryptor result readable via `.poll`. -/
  ready0 : Option HybridReady0 := none
  /-- Pending encryption request `(pk', m)` awaiting `.deliver1`. -/
  pending1 : Option (List Bool × List Bool) := none
  /-- Delivered encryptor output readable via `.poll`. -/
  ready1 : Option PKEOutput := none
  /-- First-write-wins table recording `(c, m)` for honest-key encryptions. -/
  table : List (List Bool × List Bool) := []
  /-- Number of honest-key encryptions delivered so far. -/
  encCount : ℕ := 0
  deriving DecidableEq, Repr

/-- Hybrid protocol machine interpolating between `pkeProtocol E` (`split = 0`) and `fpke` +
`pkeSim E` (`split` above the query count, for `(0 : Fin 2) ∉ C`). Coin draws are deferred to
`.deliver0` and `.deliver1`; the first `split` honest-key encryptions encrypt `E.dummy κ m` while
recording the real plaintext `m` in `table`, and later honest-key encryptions encrypt `m`. -/
@[expose] def hybridMachine (E : WordPKEScheme) (split : ℕ) :
    Protocol 2 PKEInput PKEOutput PKENetQ Unit :=
  fun κ _ =>
  { State := HybridPKEState
    init := pure {}
    handle := fun q s =>
      match q with
      | .inl (i, x) =>
        if i = 0 then
          match x with
          | .keyGen => pure (none, if s.keys.isNone && s.pending0.isNone then
              { s with pending0 := some .keyGen } else s)
          | .decrypt c => pure (none, if s.keys.isSome && s.pending0.isNone then
              { s with pending0 := some (.decrypt c) } else s)
          | .poll => match s.ready0 with
            | none => pure (none, s)
            | some (.publicKey pk) => pure (some (.publicKey pk), s)
            | some (.decryptTable c) => pure (some (.plaintext (s.table.lookup c)), s)
            | some (.plaintext _ m?) => pure (some (.plaintext m?), s)
          | .encrypt _ _ => pure (none, s)
        else
          match x with
          | .encrypt pk' m => pure (none, if s.pending1.isNone && E.validMsg κ m then
              { s with pending1 := some (pk', m) } else s)
          | .poll => pure (s.ready1, s)
          | _ => pure (none, s)
      | .inr .deliver0 =>
        match s.pending0 with
        | some .keyGen => do
          let keys ← ProbOracleComp.sample (E.keyGen κ)
          pure ((), { s with
            keys := some keys, pending0 := none, ready0 := some (.publicKey keys.1) })
        | some (.decrypt c) =>
          let r0' :=
            if (s.table.lookup c).isSome then HybridReady0.decryptTable c
            else HybridReady0.plaintext c (s.keys.elim none fun ks => E.decrypt κ ks.2 c)
          pure ((), { s with pending0 := none, ready0 := some r0' })
        | none => pure ((), s)
      | .inr .deliver1 =>
        match s.pending1 with
        | some (pk', m) =>
          if s.keys.map Prod.fst == some pk' then do
            let msg := if s.encCount < split then E.dummy κ m else m
            let c ← ProbOracleComp.sample (E.encrypt κ pk' msg)
            pure ((), { s with
              pending1 := none, ready1 := some (.ciphertext c)
              table := insertTableIfAbsent s.table c m, encCount := s.encCount + 1 })
          else do
            let c ← ProbOracleComp.sample (E.encrypt κ pk' m)
            pure ((), { s with pending1 := none, ready1 := some (.ciphertext c) })
        | none => pure ((), s) }

/-- Semantic stateful step oracle of `corruptRouter C (hybridMachine E split κ C)`. -/
@[expose] noncomputable def hybridOracle (E : WordPKEScheme) (split κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) → StateT HybridPKEState PMF
      (execSpec 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit) q) :=
  fun q s => Machine.closeEval (((corruptRouter C (hybridMachine E split κ C)).handle q).run s)

/-! ### Computational UC profiles -/

/-- Library construction (no cited definition): simulator-independent real-world computational UC
profile for `pkeProtocol E`. Every strict-PPT adversary `A` is eligible (no extra restriction on
`A`). When `(0 : Fin 2) ∈ C`, every strict-PPT environment `Z` is admitted unconditionally. Both
`(0 : Fin 2) ∈ C` and `C = {1}` use `pkeProtocol`'s sealed-coin black-box port corruption model
(`pkeProtocol E` ignores `C`, seals `(pk, sk)` inside `RealPKEState`, and discards key-generation
and encryption coins without exposing them on any port, while `fpke` still masks and records
party `1`'s honest-key encryptions at `C = {1}`). When `(0 : Fin 2) ∉ C`, `Z` is restricted to
strict-PPT testers satisfying purely source-side `Computational.ExecCap`
(`Computational.AdversaryCap` plus `Computational.ProtocolCap` on `pkeProtocol E`), with no
dependence on `pkeSim E` or `fpke`. -/
@[expose] def pkeSourceProfile (E : WordPKEScheme) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 PKEInput PKEOutput PKENetQ Unit Q R where
  network := pkeRealNetPort
  adversary _ := True
  tester A C Z :=
    (0 : Fin 2) ∉ C →
      Computational.ExecCap pkePartyPort pkeNetPort control (pkeProtocol E) A C Z

/-! ### Shared `corruptRouter` preservation and lowering helpers -/

private theorem runWith_encodeOracle_lowerWith_of_repliesFit
    {ιE α : Type} {E : ιE → Type} (m : Machine OracleSpec.empty E) (iE : WordInterface E)
    (b L : ℕ) (prog : ProbOracleComp E α) (s0 : m.State) (u : Unit)
    (hfit : RepliesFitOn m WordInterface.empty iE b L (fun q => q.1.elim) prog s0 u) :
    ProbOracleComp.runWith (iE.encodeOracle fun q s => Machine.closeEval ((m.handle q).run s))
        (prog.lowerWith iE L) s0 =
      ProbOracleComp.runWith (fun q s => Machine.closeEval ((m.handle q).run s)) prog s0 := by
  induction hfit with
  | pure a st _ => simp [ProbOracleComp.lowerWith]
  | @coin k cont st _ _ ih =>
    have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont =
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
    rw [hk, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
    exact congrArg _ (funext ih)
  | @query q cont st u fits _ ih =>
    cases u
    have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont =
        (ProbOracleComp.query q >>= cont) := rfl
    rw [hq, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, iE.encodeOracle_apply, iE.decodeQuery_request,
      PMF.map_comp, PMF.bind_map, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
    have hmem : (x, ()) ∈ (ProbOracleComp.runWith
        (fun r : WordInterface.empty.Channel × List Bool => r.1.elim)
        (ProbOracleComp.lowerWith WordInterface.empty b ((m.handle q).run st)) ()).support := by
      rw [runWith_lowerWith_empty]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
    have hlen : (iE.reply q x.1).length ≤ L := fits (x, ()) hmem
    simp only [Function.comp_def, Prod.map, id_eq, List.take_of_length_le hlen,
      iE.decodeReply_reply]
    exact ih (x, ()) hmem

private theorem hybridMachine_party_support_cases {E : WordPKEScheme} {split κ : ℕ}
    {C : Finset (Fin 2)} {i : Fin 2} {x : PKEInput} {s t : HybridPKEState}
    {a : Option PKEOutput}
    (ht : (a, t) ∈ (Machine.closeEval (((hybridMachine E split κ C).handle (.inl (i, x))).run
      s)).support) :
    t = s ∨
    (s.keys = none ∧ s.pending0 = none ∧ t = { s with pending0 := some .keyGen }) ∨
    (∃ c, s.keys.isSome = true ∧ s.pending0 = none ∧
      t = { s with pending0 := some (.decrypt c) }) ∨
    (∃ pk' m, s.pending1 = none ∧ E.validMsg κ m = true ∧
      t = { s with pending1 := some (pk', m) }) := by
  rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · cases x with
    | keyGen =>
      dsimp only [hybridMachine, StateT.run] at ht; simp only [↓reduceIte] at ht
      split_ifs at ht with hc
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
        obtain ⟨hk, hp⟩ := Bool.and_eq_true_iff.mp hc
        exact Or.inr (Or.inl ⟨Option.isNone_iff_eq_none.mp hk,
          Option.isNone_iff_eq_none.mp hp, rfl⟩)
      · exact Or.inl (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2
    | decrypt c =>
      dsimp only [hybridMachine, StateT.run] at ht; simp only [↓reduceIte] at ht
      split_ifs at ht with hc
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
        obtain ⟨hk, hp⟩ := Bool.and_eq_true_iff.mp hc
        exact Or.inr (Or.inr (Or.inl ⟨c, hk, Option.isNone_iff_eq_none.mp hp, rfl⟩))
      · exact Or.inl (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2
    | poll =>
      dsimp only [hybridMachine, StateT.run] at ht; simp only [↓reduceIte] at ht
      rcases r0 with _ | (_ | _ | _) <;>
        exact Or.inl (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2
    | encrypt _ _ =>
      dsimp only [hybridMachine, StateT.run] at ht; simp only [↓reduceIte] at ht
      exact Or.inl (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2
  · cases x with
    | encrypt pk' m =>
      dsimp only [hybridMachine, StateT.run] at ht; simp only [one_ne_zero, ↓reduceIte] at ht
      split_ifs at ht with hc
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
        obtain ⟨hp, hv⟩ := Bool.and_eq_true_iff.mp hc
        exact Or.inr (Or.inr (Or.inr ⟨pk', m, Option.isNone_iff_eq_none.mp hp, hv, rfl⟩))
      · exact Or.inl (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2
    | keyGen | decrypt _ | poll =>
      dsimp only [hybridMachine, StateT.run] at ht; simp only [one_ne_zero, ↓reduceIte] at ht
      exact Or.inl (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2

private theorem routed_rel_of_protocol (C : Finset (Fin 2))
    (P : Machine OracleSpec.empty (protocolSpec 2 PKEInput PKEOutput PKENetQ Unit))
    (R : P.State → P.State → Prop) (hrefl : ∀ s, R s s)
    (hprot : ∀ (q : (Fin 2 × PKEInput) ⊕ PKENetQ) (s : P.State) (a) (t : P.State),
      (a, t) ∈ (Machine.closeEval ((P.handle q).run s)).support → R s t)
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (s : P.State) (a) (t : P.State)
    (ht : (a, t) ∈ (Machine.closeEval (((corruptRouter C P).handle q).run s)).support) :
    R s t := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hi] at ht
      exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hrefl s
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi] at ht
      exact hprot (.inl (i, x)) s a t ht
  · by_cases hi : i ∈ C
    · rw [closeEval_corruptRouter_inr_inl_mem C P hi] at ht
      obtain ⟨⟨r, u⟩, hu, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      exact (Prod.mk.inj hEq).2 ▸ hprot (.inl (i, x)) s r u hu
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hi] at ht
      exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hrefl s
  · rw [closeEval_corruptRouter_inr_inr C P] at ht
    obtain ⟨⟨r, u⟩, hu, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    exact (Prod.mk.inj hEq).2 ▸ hprot (.inr nq) s r u hu

/-! ### Endpoint 1: `pkeProtocol E` equals `hybridOracle E 0` under `E.Correct` -/

private def toRealReady0 : Option HybridReady0 → Option RealReady0
  | none => none
  | some (.publicKey _) => some .keyReady
  | some (.decryptTable c) => some (.decrypt c)
  | some (.plaintext c _) => some (.decrypt c)

private noncomputable def hybridPending0Dist (E : WordPKEScheme) (κ : ℕ) :
    Option PKEPending0 → PMF (Option RealPending0)
  | none => PMF.pure none
  | some .keyGen => (E.keyGen κ).eval.map (fun ks => some (.keyGen ks))
  | some (.decrypt c) => PMF.pure (some (.decrypt c))

private noncomputable def hybridPending1Dist (E : WordPKEScheme) (κ : ℕ) :
    Option (List Bool × List Bool) → PMF (Option (List Bool))
  | none => PMF.pure none
  | some (pk', m) => (E.encrypt κ pk' m).eval.map some

private noncomputable def relateHybridToReal (E : WordPKEScheme) (κ : ℕ) (h : HybridPKEState) :
    PMF RealPKEState :=
  (hybridPending0Dist E κ h.pending0).bind fun p0 =>
    (hybridPending1Dist E κ h.pending1).map fun p1 =>
      ⟨h.keys, p0, toRealReady0 h.ready0, p1, h.ready1⟩

private structure Hybrid0Inv (E : WordPKEScheme) (κ : ℕ) (h : HybridPKEState) : Prop where
  keys_supp : ∀ ks, h.keys = some ks → ks ∈ (E.keyGen κ).eval.support
  p0_keyGen : h.pending0 = some .keyGen → h.keys = none
  p0_decrypt : ∀ c, h.pending0 = some (.decrypt c) → h.keys.isSome = true
  r0_pk : ∀ pk, h.ready0 = some (.publicKey pk) → h.keys.map Prod.fst = some pk
  r0_table : ∀ c, h.ready0 = some (.decryptTable c) → (h.table.lookup c).isSome = true
  r0_plain : ∀ c m?, h.ready0 = some (.plaintext c m?) →
    ∃ ks, h.keys = some ks ∧ E.decrypt κ ks.2 c = m?
  p1_valid : ∀ pk' m, h.pending1 = some (pk', m) → E.validMsg κ m = true
  table_corr : ∀ c m, h.table.lookup c = some m →
    ∃ ks, h.keys = some ks ∧ E.decrypt κ ks.2 c = some m

private theorem hybrid0Inv_protocol_preserve {E : WordPKEScheme} (hCorr : E.Correct) (κ : ℕ)
    (C : Finset (Fin 2)) (q : (Fin 2 × PKEInput) ⊕ PKENetQ) (s : HybridPKEState)
    (hs : Hybrid0Inv E κ s) (a : protocolSpec 2 PKEInput PKEOutput PKENetQ Unit q)
    (t : HybridPKEState)
    (ht : (a, t) ∈ (Machine.closeEval (((hybridMachine E 0 κ C).handle q).run s)).support) :
    Hybrid0Inv E κ t := by
  rcases q with ⟨i, x⟩ | (_ | _)
  · rcases hybridMachine_party_support_cases ht with
      rfl | ⟨hk, _, rfl⟩ | ⟨c, hk, _, rfl⟩ | ⟨pk', m, _, hv, rfl⟩
    · exact hs
    · exact { hs with p0_keyGen := fun _ => hk, p0_decrypt := fun _ h => (by cases h) }
    · exact { hs with p0_keyGen := fun h => (by cases h), p0_decrypt := fun _ _ => hk }
    · exact { hs with p1_valid := fun _ _ h => (by cases h; exact hv) }
  · rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
    dsimp only [hybridMachine, StateT.run] at ht
    rcases p0 with _ | (_ | c)
    · exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hs
    · obtain ⟨ks, hks, hEq⟩ := Machine.mem_support_closeEval_bind.mp ht
      rw [Machine.closeEval_sample] at hks
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
      have hnone : keys = none := hs.p0_keyGen rfl
      exact ⟨fun _ h => (by cases h; exact hks), fun h => (by cases h), fun _ h => (by cases h),
        fun _ h => (by cases h; rfl), fun _ h => (by cases h), fun _ _ h => (by cases h),
        hs.p1_valid, fun c m hlu => by
          obtain ⟨_, h, _⟩ := hs.table_corr c m hlu; rw [hnone] at h; cases h⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
      obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp (hs.p0_decrypt c rfl)
      dsimp only at hks; subst hks
      exact { hs with
        p0_keyGen := fun h => (by cases h)
        p0_decrypt := fun _ h => (by cases h)
        r0_pk := fun _ h => by dsimp only at h; split_ifs at h <;> cases h
        r0_table := fun _ h => by dsimp only at h; split_ifs at h with hlu <;> cases h; exact hlu
        r0_plain := fun _ _ h => by
          dsimp only at h; split_ifs at h <;> cases h; exact ⟨ks, rfl, rfl⟩ }
  · rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
    rcases p1 with _ | ⟨pk', m⟩ <;> dsimp only [hybridMachine, StateT.run] at ht
    · exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hs
    · by_cases hmatch : (keys.map Prod.fst == some pk') = true
      · simp only [hmatch, ↓reduceIte, Nat.not_lt_zero] at ht
        obtain ⟨c, hc, hEq⟩ := Machine.mem_support_closeEval_bind.mp ht
        rw [Machine.closeEval_sample] at hc
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
        have hmap : keys.map Prod.fst = some pk' := eq_of_beq hmatch
        rcases keys with _ | ks; · cases hmap
        simp only [Option.map_some, Option.some.injEq] at hmap
        have hdec := hCorr κ ks (hs.keys_supp ks rfl) m (hs.p1_valid pk' m rfl) c (hmap ▸ hc)
        refine { hs with
          p1_valid := fun _ _ h => by cases h
          r0_table := fun c0 hr => by
            obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.mp (hs.r0_table c0 hr)
            simp [lookup_insertTableIfAbsent_of_some hm0]
          table_corr := fun c0 m0 hlu => ?_ }
        unfold insertTableIfAbsent at hlu; split_ifs at hlu
        · exact hs.table_corr c0 m0 hlu
        · dsimp only [List.lookup] at hlu
          cases heq : (c0 == c) with
          | true => rw [heq] at hlu; cases hlu; exact ⟨ks, rfl, (eq_of_beq heq : c0 = c) ▸ hdec⟩
          | false => rw [heq] at hlu; exact hs.table_corr c0 m0 hlu
      · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at ht
        obtain ⟨_, _, hEq⟩ := Machine.mem_support_closeEval_bind.mp ht
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
        exact { hs with p1_valid := fun _ _ h => by cases h }

private theorem hybrid0_to_real_protocol_step (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ PKENetQ) (s : HybridPKEState) (hs : Hybrid0Inv E κ s) :
    (Machine.closeEval (((hybridMachine E 0 κ C).handle q).run s)).bind
      (fun p => (relateHybridToReal E κ p.2).map (p.1, ·)) =
      (relateHybridToReal E κ s).bind
        (fun r => Machine.closeEval (((pkeProtocol E κ C).handle q).run r)) := by
  rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
  rcases q with ⟨i, x⟩ | (_ | _)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x with
      | keyGen =>
        cases keys <;> rcases p0 with _ | (_ | c)
        · simp only [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending0Dist,
            StateT.run, Option.isNone_none, Bool.and_true, ↓reduceIte, Machine.closeEval_pure,
            Machine.closeEval_bind, Machine.closeEval_sample, PMF.map, PMF.pure_bind,
            PMF.bind_bind, Function.comp_def]
          exact PMF.bind_comm _ _ _
        all_goals
          simp [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending0Dist, StateT.run,
            PMF.map]
      | decrypt c =>
        cases keys <;> rcases p0 with _ | (_ | _) <;>
          simp [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending0Dist, StateT.run,
            PMF.map]
      | poll =>
        rcases r0 with _ | (pk | c | ⟨c, m?⟩)
        · simp [hybridMachine, pkeProtocol, relateHybridToReal, toRealReady0, StateT.run, PMF.map]
        · have hpk : (keys.map Prod.fst).map PKEOutput.publicKey = some (.publicKey pk) := by
            rw [hs.r0_pk pk rfl]; rfl
          simp only [hybridMachine, pkeProtocol, relateHybridToReal, toRealReady0, StateT.run,
            ↓reduceIte, hpk, Machine.closeEval_pure, PMF.pure_bind, PMF.map, PMF.bind_bind,
            Function.comp_def]
        · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hs.r0_table c rfl)
          obtain ⟨ks, rfl, hdec⟩ := hs.table_corr c m hm
          simp [hybridMachine, pkeProtocol, relateHybridToReal, toRealReady0, StateT.run, hm,
            hdec, PMF.map]
        · obtain ⟨ks, rfl, hdec⟩ := hs.r0_plain c m? rfl
          simp [hybridMachine, pkeProtocol, relateHybridToReal, toRealReady0, StateT.run, hdec,
            PMF.map]
      | encrypt _ _ =>
        simp [hybridMachine, pkeProtocol, relateHybridToReal, StateT.run, PMF.map]
    · cases x with
      | encrypt pk' m =>
        cases p1 <;> cases hv : E.validMsg κ m <;>
          simp [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending1Dist, StateT.run,
            hv, PMF.map, Function.comp_def]
      | poll | keyGen | decrypt _ =>
        simp [hybridMachine, pkeProtocol, relateHybridToReal, StateT.run, PMF.map]
  · rcases p0 with _ | (_ | c)
    · simp [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending0Dist, StateT.run, PMF.map]
    · simp [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending0Dist, toRealReady0,
        StateT.run, PMF.map]
    · simp only [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending0Dist, StateT.run]
      split_ifs <;> simp [toRealReady0, PMF.map]
  · rcases p1 with _ | ⟨pk', m⟩
    · simp [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending1Dist, StateT.run, PMF.map]
    · simp only [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending1Dist, StateT.run,
        Nat.not_lt_zero, ↓reduceIte]
      split_ifs <;> (uc_norm [PMF.map]; exact PMF.bind_comm _ _ _)

namespace UCPKEInternal

/-- Transport a one-step simulation relation through a reply map `f`. -/
theorem sim_step_map {S T α β : Type} (relate : S → PMF T) (s : S) (f : α → β)
    (μ : PMF (α × S)) (ν : T → PMF (α × T))
    (h : μ.bind (fun p => (relate p.2).map (p.1, ·)) = (relate s).bind ν) :
    (μ.map fun p => (f p.1, p.2)).bind (fun p => (relate p.2).map (p.1, ·)) =
      (relate s).bind fun t => (ν t).map fun p => (f p.1, p.2) := by
  have hm := congrArg (PMF.map fun p : α × T => (f p.1, p.2)) h
  simpa only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] using hm

/-- Routed execution step oracle induced by a protocol-level step oracle under static
corruptions `C`. -/
@[expose] noncomputable def routeOracle {n : ℕ} {I O NQ NR T : Type} (C : Finset (Fin n))
    (oR : (q : (Fin n × I) ⊕ NQ) → StateT T PMF (protocolSpec n I O NQ NR q)) :
    (q : (Fin n × I) ⊕ RoutedNetQ n I NQ) →
      StateT T PMF (execSpec n I O (RoutedNetQ n I NQ) (RoutedNetR O NR) q)
  | .inl (i, x), t => if i ∈ C then PMF.pure (none, t) else oR (.inl (i, x)) t
  | .inr (.inl (i, x)), t =>
    if i ∈ C then (oR (.inl (i, x)) t).map fun p => (.inl p.1, p.2)
    else PMF.pure (.inl none, t)
  | .inr (.inr nq), t => (oR (.inr nq) t).map fun p => (.inr p.1, p.2)

/-- Lift a protocol-level one-step simulation relation through `corruptRouter C`. -/
theorem sim_step_corruptRouter {n : ℕ} {I O NQ NR T : Type} (C : Finset (Fin n))
    (m : Machine OracleSpec.empty (protocolSpec n I O NQ NR)) (relate : m.State → PMF T)
    (oR : (q : (Fin n × I) ⊕ NQ) → StateT T PMF (protocolSpec n I O NQ NR q)) (s : m.State)
    (hproto : ∀ pq,
      (Machine.closeEval ((m.handle pq).run s)).bind (fun p => (relate p.2).map (p.1, ·)) =
        (relate s).bind (oR pq))
    (q : (Fin n × I) ⊕ RoutedNetQ n I NQ) :
    (Machine.closeEval (((corruptRouter C m).handle q).run s)).bind
        (fun p => (relate p.2).map (p.1, ·)) =
      (relate s).bind fun t => routeOracle C oR q t := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · by_cases hi : i ∈ C
    · uc_norm [corruptRouter_handle_inl_of_mem C m hi, routeOracle, hi, ↓reduceIte, PMF.map]
    · simp only [corruptRouter_handle_inl_of_notMem C m hi, routeOracle, hi, ↓reduceIte]
      exact hproto (.inl (i, x))
  · by_cases hi : i ∈ C
    · rw [closeEval_corruptRouter_inr_inl_mem C m hi x s]
      simp only [routeOracle, hi, ↓reduceIte]
      exact sim_step_map relate s Sum.inl _ _ (hproto (.inl (i, x)))
    · uc_norm [corruptRouter_handle_inr_inl_of_notMem C m hi, routeOracle, hi, ↓reduceIte, PMF.map]
  · rw [closeEval_corruptRouter_inr_inr C m nq s]
    exact sim_step_map relate s Sum.inr _ _ (hproto (.inr nq))

end UCPKEInternal

open UCPKEInternal

private theorem hybrid0_to_real_step (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (s : HybridPKEState)
    (hs : Hybrid0Inv E κ s) :
    (hybridOracle E 0 κ C q s).bind (fun p => (relateHybridToReal E κ p.2).map (p.1, ·)) =
      (relateHybridToReal E κ s).bind
        (fun r => Machine.closeEval (((corruptRouter C (pkeProtocol E κ C)).handle q).run r)) := by
  let oP : (pq : (Fin 2 × PKEInput) ⊕ PKENetQ) → StateT RealPKEState PMF _ := fun pq r =>
    Machine.closeEval (((pkeProtocol E κ C).handle pq).run r)
  refine (sim_step_corruptRouter C (hybridMachine E 0 κ C) (relateHybridToReal E κ) oP s
    (fun pq => hybrid0_to_real_protocol_step E κ C pq s hs) q).trans
    (congrArg (PMF.bind _) (funext fun r => ?_))
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · by_cases hi : i ∈ C
    · simp only [routeOracle, hi, ↓reduceIte, corruptRouter_handle_inl_of_mem C _ hi]
      exact (Machine.closeEval_pure (none, r)).symm
    · simp only [routeOracle, hi, ↓reduceIte, corruptRouter_handle_inl_of_notMem C _ hi]; rfl
  · by_cases hi : i ∈ C
    · simp only [routeOracle, hi, ↓reduceIte]
      exact (closeEval_corruptRouter_inr_inl_mem C (pkeProtocol E κ C) hi x r).symm
    · simp only [routeOracle, hi, ↓reduceIte, corruptRouter_handle_inr_inl_of_notMem C _ hi]
      exact (Machine.closeEval_pure (Sum.inl none, r)).symm
  · exact (closeEval_corruptRouter_inr_inr C (pkeProtocol E κ C) nq r).symm

/-- Exact word-oracle endpoint equality at `split = 0`: under `E.Correct`, running any word
program `wprog` against `pkeExecWire.encodeOracle (hybridOracle E 0 κ C)` yields the same output
distribution as running `wprog` against the encoded step oracle of
`corruptRouter C (pkeProtocol E κ C)` from its initial state. -/
theorem eval_runWith_hybrid_zero_eq_real {E : WordPKEScheme} (hCorr : E.Correct)
    (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (wprog : FunctionOracleComp pkeExecWire.Channel α) :
    (ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle E 0 κ C)) wprog {}).map
        Prod.fst =
      (ProbOracleComp.runWith
        (pkeExecWire.encodeOracle fun q s =>
          Machine.closeEval (((corruptRouter C (pkeProtocol E κ C)).handle q).run s))
        wprog ⟨none, none, none, none, none⟩).map Prod.fst := by
  let oReal : (q : _) → StateT RealPKEState PMF _ := fun q s =>
    Machine.closeEval (((corruptRouter C (pkeProtocol E κ C)).handle q).run s)
  have hinv0 : Hybrid0Inv E κ {} :=
    ⟨fun _ h => (by cases h), fun h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), fun _ _ h => (by simp [List.lookup] at h)⟩
  have hpres : ∀ q s, Hybrid0Inv E κ s → ∀ w t,
      (w, t) ∈ (pkeExecWire.encodeOracle (hybridOracle E 0 κ C) q s).support →
        Hybrid0Inv E κ t := by
    intro ⟨ch, w⟩ s hs _ t ht
    rw [WordInterface.encodeOracle_apply] at ht
    obtain ⟨⟨a, u⟩, hu, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
    exact routed_rel_of_protocol C (hybridMachine E 0 κ C)
      (fun u v => Hybrid0Inv E κ u → Hybrid0Inv E κ v) (fun _ h => h)
      (fun pq u r v hv hu => hybrid0Inv_protocol_preserve hCorr κ C pq u hu r v hv)
      (pkeExecWire.decodeQuery ch w) s a u hu hs
  have hstep : ∀ q s, Hybrid0Inv E κ s →
      (pkeExecWire.encodeOracle (hybridOracle E 0 κ C) q s).bind
        (fun p => (relateHybridToReal E κ p.2).map (p.1, ·)) =
      (relateHybridToReal E κ s).bind (fun r => pkeExecWire.encodeOracle oReal q r) := by
    intro ⟨ch, w⟩ s hs
    simp only [WordInterface.encodeOracle_apply]
    exact sim_step_map (relateHybridToReal E κ) s
      (pkeExecWire.reply (pkeExecWire.decodeQuery ch w)) _ _
      (hybrid0_to_real_step E κ C (pkeExecWire.decodeQuery ch w) s hs)
  have hsim := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_simulation_of_invariant
    (pkeExecWire.encodeOracle (hybridOracle E 0 κ C)) (pkeExecWire.encodeOracle oReal)
    (relateHybridToReal E κ) (Hybrid0Inv E κ) hpres hstep wprog {} hinv0)
  have hrel0 : relateHybridToReal E κ {} =
      PMF.pure (⟨none, none, none, none, none⟩ : RealPKEState) := by
    simp [relateHybridToReal, hybridPending0Dist, hybridPending1Dist, toRealReady0]
  uc_norm [hrel0, PMF.map, PMF.bind_const] at hsim
  exact hsim

/-- Exact lowered endpoint equality at `split = 0`: under `E.Correct` and a `RepliesFitOn` reply
cap `L` on `corruptRouter C (pkeProtocol E κ C)`, running `prog` against `pkeProtocol E` yields the
same output distribution as running its lowered word program against
`pkeExecWire.encodeOracle (hybridOracle E 0 κ C)`. -/
theorem eval_run_pkeProtocol_eq_runWith_hybrid_zero {E : WordPKEScheme} (hCorr : E.Correct)
    (κ : ℕ) (C : Finset (Fin 2)) (b L : ℕ) {α : Type}
    (prog : ProbOracleComp (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) α)
    (hfit : ∀ s0 ∈ (corruptRouter C (pkeProtocol E κ C)).init.eval.support,
      RepliesFitOn (corruptRouter C (pkeProtocol E κ C))
        WordInterface.empty pkeExecWire b L (fun q => q.1.elim) prog s0 ()) :
    ((corruptRouter C (pkeProtocol E κ C)).run prog).eval =
      (ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle E 0 κ C))
        (prog.lowerWith pkeExecWire L) {}).map Prod.fst := by
  let sR0 : (corruptRouter C (pkeProtocol E κ C)).State :=
    (⟨none, none, none, none, none⟩ : RealPKEState)
  have hinit : (corruptRouter C (pkeProtocol E κ C)).init.eval = PMF.pure sR0 := by
    simp [corruptRouter, pkeProtocol, sR0]
  have hs0 : sR0 ∈ (corruptRouter C (pkeProtocol E κ C)).init.eval.support :=
    hinit ▸ (PMF.mem_support_pure_iff _ _).mpr rfl
  rw [SSP.eval_run_eq_runWith, hinit, PMF.pure_bind]
  exact (congrArg (PMF.map Prod.fst) (runWith_encodeOracle_lowerWith_of_repliesFit
    (corruptRouter C (pkeProtocol E κ C)) pkeExecWire b L prog sR0 () (hfit sR0 hs0)).symm).trans
    (eval_runWith_hybrid_zero_eq_real hCorr κ C (prog.lowerWith pkeExecWire L)).symm

/-! ### Endpoint 2: `hybridOracle E split` equals `fpke` + `pkeSim E` (`0 ∉ C`) -/

namespace UCPKEInternal

/-- Forget the carried ciphertext in `HybridReady0.plaintext`, projecting to `PKEReady0`. -/
@[expose] def toPKEReady0 : HybridReady0 → PKEReady0
  | .publicKey pk => .publicKey pk
  | .decryptTable c => .decryptTable c
  | .plaintext _ m? => .plaintext m?

end UCPKEInternal

private def hybridToIdeal (κ : ℕ) (h : HybridPKEState) :
    Option (List Bool × List Bool) × PKEState :=
  (h.keys,
    { secParam := κ, decryptorCorrupt := false, pk := h.keys.map Prod.fst
      pending0 := h.pending0, ready0 := h.ready0.map toPKEReady0
      pending1 := h.pending1, ready1 := h.ready1, table := h.table })

namespace UCPKEInternal

/-- Reachable invariant of `hybridMachine`: a pending `.keyGen` implies no key pair is
installed yet. -/
@[expose] def hybridKeyGenInv (h : HybridPKEState) : Prop :=
  h.pending0 = some .keyGen → h.keys = none

/-- Each step of `hybridOracle` preserves `hybridKeyGenInv` and increases `encCount` by at
most `1`. -/
theorem hybridStep_count_and_inv (E : WordPKEScheme) (split κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (s : HybridPKEState)
    (hs : hybridKeyGenInv s) (a) (t : HybridPKEState)
    (ht : (a, t) ∈ (hybridOracle E split κ C q s).support) :
    hybridKeyGenInv t ∧ t.encCount ≤ s.encCount + 1 := by
  refine routed_rel_of_protocol C (hybridMachine E split κ C)
    (fun u v => hybridKeyGenInv u → hybridKeyGenInv v ∧ v.encCount ≤ u.encCount + 1)
    (fun u hu => ⟨hu, Nat.le_succ _⟩) (fun pq u r v hv hu => ?_) q s a t ht hs
  rcases pq with ⟨i, x⟩ | (_ | _)
  · rcases hybridMachine_party_support_cases hv with
      rfl | ⟨hk, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · exact ⟨hu, Nat.le_succ _⟩
    · exact ⟨fun _ => hk, Nat.le_succ _⟩
    · exact ⟨fun h => (by cases h), Nat.le_succ _⟩
    · exact ⟨hu, Nat.le_succ _⟩
  · rcases u with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
    rcases p0 with _ | (_ | _) <;> dsimp only [hybridMachine, StateT.run] at hv
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hv)
      exact ⟨hu, Nat.le_succ _⟩
    · obtain ⟨_, _, hEq⟩ := Machine.mem_support_closeEval_bind.mp hv
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
      exact ⟨fun h => (by cases h), Nat.le_succ _⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hv)
      exact ⟨fun h => (by cases h), Nat.le_succ _⟩
  · rcases u with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
    rcases p1 with _ | ⟨pk', m⟩ <;> dsimp only [hybridMachine, StateT.run] at hv
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hv)
      exact ⟨hu, Nat.le_succ _⟩
    · by_cases hmatch : (keys.map Prod.fst == some pk') = true <;>
        (simp only [hmatch, ↓reduceIte] at hv
         obtain ⟨_, _, hEq⟩ := Machine.mem_support_closeEval_bind.mp hv
         obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
         exact ⟨hu, by simp⟩)

end UCPKEInternal

private theorem hybrid_party_to_ideal (E : WordPKEScheme) (split κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : PKEInput) (s : HybridPKEState) :
    (Machine.closeEval (((hybridMachine E split κ C).handle (.inl (i, x))).run s)).map
      (fun p => (p.1, hybridToIdeal κ p.2)) =
      (((fpke E.validMsg E.dummy).onInput i x (hybridToIdeal κ s).2).eval).map
        (fun p => (p.1, s.keys, p.2)) := by
  rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
  fin_cases i
  · cases x with
    | keyGen | decrypt _ => cases keys <;> cases p0 <;>
        simp [hybridMachine, fpke, PKEState.input, hybridToIdeal, StateT.run]
    | poll => rcases r0 with _ | (_ | _ | _) <;>
        simp [hybridMachine, fpke, PKEState.input, hybridToIdeal, toPKEReady0, StateT.run]
    | encrypt _ _ => simp [hybridMachine, fpke, PKEState.input, hybridToIdeal, StateT.run]
  · cases x with
    | encrypt _ m => cases p1 <;> cases hv : E.validMsg κ m <;>
        simp [hybridMachine, fpke, PKEState.input, hybridToIdeal, StateT.run, hv]
    | poll | keyGen | decrypt _ =>
        simp [hybridMachine, fpke, PKEState.input, hybridToIdeal, StateT.run]

private theorem hybrid_to_ideal_step (E : WordPKEScheme) (split κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (s : HybridPKEState)
    (hinv : hybridKeyGenInv s) (hlt : s.encCount < split) :
    (hybridOracle E split κ C q s).map (fun p => (p.1, hybridToIdeal κ p.2)) =
      Machine.closeEval (((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).handle
        q).run (hybridToIdeal κ s)) := by
  rcases q with ⟨i, x⟩ | nq
  · refine Eq.trans ?_ (closeEval_execMachine_ideal_inl (fpke E.validMsg E.dummy) (pkeSim E)
      κ C i x (hybridToIdeal κ s)).symm
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, hybridOracle, corruptRouter_handle_inl_of_mem C _ hi]
      exact (congrArg (PMF.map _) (Machine.closeEval_pure (none, s))).trans (PMF.pure_map _ _)
    · simp only [hi, ↓reduceIte, hybridOracle, corruptRouter_handle_inl_of_notMem C _ hi]
      exact hybrid_party_to_ideal E split κ C i x s
  refine Eq.trans ?_ (closeEval_execMachine_ideal_inr (fpke E.validMsg E.dummy) (pkeSim E) κ C nq
    (hybridToIdeal κ s).1 (hybridToIdeal κ s).2).symm
  rcases nq with ⟨i, x⟩ | nq
  · by_cases hi : i ∈ C
    · refine (congrArg (PMF.map (fun p : RoutedNetR PKEOutput Unit × HybridPKEState =>
          (p.1, hybridToIdeal κ p.2)))
          (closeEval_corruptRouter_inr_inl_mem C (hybridMachine E split κ C) hi x s)).trans ?_
      simp only [pkeSim, queryNet, StateT.run, fpke, hybridMachine, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, idealNetOracle_inl, hi, ↓reduceIte, PMF.bind_map,
        PMF.map_bind, PMF.map_comp, Function.comp_def]
      have hp := congrArg (PMF.map fun p : Option PKEOutput × _ => (Sum.inl (β := Unit) p.1, p.2))
        (hybrid_party_to_ideal E split κ C i x s)
      simp only [PMF.map_comp, Function.comp_def, fpke] at hp
      refine hp.trans (congrArg (PMF.bind _) (funext fun a => ?_))
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      rfl
    · refine (congrArg (PMF.map (fun p : RoutedNetR PKEOutput Unit × HybridPKEState =>
          (p.1, hybridToIdeal κ p.2)))
          (closeEval_corruptRouter_inr_inl_notMem C (hybridMachine E split κ C) hi x s)).trans ?_
      simp only [pkeSim, queryNet, StateT.run, fpke, hybridMachine, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, idealNetOracle_inl, hi, ↓reduceIte, PMF.pure_bind,
        ProbOracleComp.runWith_pure, PMF.pure_map]
  · rw [show hybridOracle E split κ C _ s = _ from closeEval_corruptRouter_inr_inr C _ nq _]
    rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
    cases nq <;> simp only [pkeSim, queryNet, StateT.run, fpke, PKEState.backdoor,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, idealNetOracle_inr]
    · rcases p0 with _ | (_ | c)
      · simp [hybridMachine, hybridToIdeal]
      · obtain rfl : keys = none := hinv rfl
        simp [hybridMachine, hybridToIdeal, toPKEReady0, idealNetOracle_inr, StateT.run,
          ProbOracleComp.runWith_sample, PMF.map, PMF.bind_bind, Function.comp_def]
      · cases hlu : (tbl.lookup c).isSome <;> cases keys <;>
          simp [hybridMachine, hybridToIdeal, toPKEReady0, hlu, idealNetOracle_inr, StateT.run]
    · rcases p1 with _ | ⟨pk', m⟩
      · simp [hybridMachine, hybridToIdeal]
      · cases hmatch : (keys.map Prod.fst == some pk')
        · simp [hybridMachine, hybridToIdeal, hmatch,
            show keys.map Prod.fst ≠ some pk' from fun h => by simp [h] at hmatch,
            idealNetOracle_inr, StateT.run, ProbOracleComp.runWith_sample, PMF.map, PMF.bind_bind,
            Function.comp_def]
        · simp [hybridMachine, hybridToIdeal, eq_of_beq hmatch, hlt, idealNetOracle_inr,
            StateT.run, ProbOracleComp.runWith_sample, PMF.map, PMF.bind_bind, Function.comp_def]

private theorem runWith_hybrid_eq_ideal_of_queryBounded (E : WordPKEScheme) (split κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (wprog : FunctionOracleComp pkeExecWire.Channel α) :
    ∀ (s0 : HybridPKEState) (rem : ℕ), wprog.IsQueryBounded rem →
      hybridKeyGenInv s0 → s0.encCount + rem ≤ split →
      let oI : pkeExecWire.Channel × List Bool →
          StateT (Option (List Bool × List Bool) × PKEState) PMF (List Bool) :=
        pkeExecWire.encodeOracle fun q st =>
          Machine.closeEval (((execMachine (fpke E.validMsg E.dummy).toProtocol
            (pkeSim E) κ C).handle q).run st)
      (ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle E split κ C)) wprog s0).map
          (fun p => (p.1, hybridToIdeal κ p.2)) =
        ProbOracleComp.runWith oI wprog (hybridToIdeal κ s0) := by
  intro s0 rem hqb hinv hle oI
  have h := congrArg (PMF.map Prod.snd) (hqb.run_interpret_bind_comm_of_invariant
    (pkeExecWire.encodeOracle (hybridOracle E split κ C)) (fun _ => oI) (fun _ => PMF.pure ())
    (hybridToIdeal κ) (fun r s => hybridKeyGenInv s ∧ s.encCount + r ≤ split)
    (fun _ _ hs => ⟨hs.1, by omega⟩) ?_ ⟨hinv, hle⟩).1
  · rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
    uc_norm [PMF.map, Prod.mk.eta] at h
    exact h
  · rintro r ⟨ch, w⟩ s ⟨hs, hcnt⟩
    refine ⟨?_, fun ans s' hmem => ?_⟩
    · have hq := hybrid_to_ideal_step E split κ C (pkeExecWire.decodeQuery ch w) s hs (by omega)
      uc_norm [oI, WordInterface.encodeOracle_apply]
      erw [← hq]
      uc_norm
    · simp only [WordInterface.encodeOracle_apply] at hmem
      obtain ⟨⟨a, u⟩, hu, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
      obtain ⟨hinv1, hcnt1⟩ :=
        hybridStep_count_and_inv E split κ C (pkeExecWire.decodeQuery ch w) s hs a u hu
      exact ⟨hinv1, show u.encCount + r ≤ split by omega⟩

/-- Exact word-oracle endpoint equality at query bound `split`: when decryptor `0 : Fin 2` is
honest (`0 ∉ C`) and `wprog` issues at most `split` external queries, running `wprog` against
`pkeExecWire.encodeOracle (hybridOracle E split κ C)` yields the same output distribution as
running `wprog` against the encoded step oracle of
`execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C` from its initial state (with no
ideal-side `RepliesFitOn` assumption). -/
theorem eval_runWith_hybrid_eq_ideal_of_queryBounded (E : WordPKEScheme) (split κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) {α : Type}
    (wprog : FunctionOracleComp pkeExecWire.Channel α)
    (hqb : wprog.IsQueryBounded split) :
    (ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle E split κ C)) wprog {}).map
        Prod.fst =
      (execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).init.eval.bind fun s0 =>
        (ProbOracleComp.runWith
          (pkeExecWire.encodeOracle fun q st =>
            Machine.closeEval (((execMachine (fpke E.validMsg E.dummy).toProtocol
              (pkeSim E) κ C).handle q).run st))
          wprog s0).map Prod.fst := by
  let M := execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C
  have hinit : M.init.eval = PMF.pure (show M.State from hybridToIdeal κ {}) := by
    simp [M, execMachine, Machine.comp, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fpke, liftAdversary, pkeSim, h0, hybridToIdeal]
  have h := congrArg (PMF.map Prod.fst) (runWith_hybrid_eq_ideal_of_queryBounded E split κ C
    wprog {} split hqb (fun h => by cases h) (by simp))
  rw [PMF.map_comp] at h
  change _ = M.init.eval.bind _
  rw [hinit, PMF.pure_bind]
  exact h

/-- Exact lowered endpoint equality at query bound `split`: when decryptor `0 : Fin 2` is honest
(`0 ∉ C`), replies of the ideal execution fit `L`, and the lowered word program issues at most
`split` external queries, running `prog` against `fpke` with `pkeSim E` yields the same output
distribution as running its lowered word program against
`pkeExecWire.encodeOracle (hybridOracle E split κ C)`. -/
theorem eval_run_ideal_eq_runWith_hybrid_of_queryBounded (E : WordPKEScheme) (split κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (b L : ℕ) {α : Type}
    (prog : ProbOracleComp (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) α)
    (hfit : ∀ s0 ∈ (execMachine (fpke E.validMsg E.dummy).toProtocol
        (pkeSim E) κ C).init.eval.support,
      RepliesFitOn (execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C)
        WordInterface.empty pkeExecWire b L (fun q => q.1.elim) prog s0 ())
    (hqb : (prog.lowerWith pkeExecWire L).IsQueryBounded split) :
    ((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).run prog).eval =
      (ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle E split κ C))
        (prog.lowerWith pkeExecWire L) {}).map Prod.fst := by
  let M := execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C
  rw [eval_runWith_hybrid_eq_ideal_of_queryBounded E split κ h0 (prog.lowerWith pkeExecWire L) hqb,
    SSP.eval_run_eq_runWith]
  refine PMF.bind_congr_on_support _ _ _ fun s0 hs0 => ?_
  exact congrArg (PMF.map Prod.fst)
    (runWith_encodeOracle_lowerWith_of_repliesFit M pkeExecWire b L prog s0 () (hfit s0 hs0)).symm

end Cslib.Crypto.Protocols.UC
