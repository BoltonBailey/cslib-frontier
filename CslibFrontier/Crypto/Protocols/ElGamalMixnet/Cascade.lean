/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.ElGamalMixnet
import CslibFrontier.Crypto.Game.Eval

/-!
# Exact-PMF `k`-Server ElGamal Mixnet Cascades and Idealized-ZK Transcript Verification

This module lifts `Cslib.Crypto.Protocols.ElGamalMixnet` from a single re-encryption mix step to
`k`-server ElGamal mixnet cascades motivated by [Chaum1981]:

* **Algebraic cascade execution and collapse**: `mixCascade` applies `k` deterministic `MixServer`
  steps left-to-right, preserves the exact multiset of decrypted plaintexts (`map_dec_mixCascade`),
  and collapses into a single equivalent `MixServer` (`composeCascade`,
  `mixCascade_eq_mixStep_composeCascade`).
* **Idealized-ZK hop-by-hop transcript verification**: `idealVerifyMixHop` and
  `idealVerifyMixCascade` check existential shuffle-witness membership
  `∃ s : MixServer q n, outCts = mixStep g pk s inCts` on a public `MixTranscript` without taking
  secret server permutations or randomness as verifier inputs, proving completeness
  (`VerifiableMixnet.idealVerifyMixCascade_transcript`) and multiset-preservation soundness
  (`idealVerifyMixCascade_preserves_multiset`).
* **Exact-PMF honest-node cascade anonymity**: `mixCascadeDist` models a `k`-server cascade in
  which honest servers (`honest i = true`) run `ElGamalMixnet.shuffleDist` while corrupt servers
  apply arbitrary fixed `corrupt i : MixServer q n`. Whenever at least one server is honest and
  `c ↦ c • g` is surjective, any two plaintext-permuted input batches yield identical output laws
  (`mixCascadeDist_eq_of_honest_node`) and `Game.advantage = 0`
  (`mixnetUnlinkability_advantage_zero_of_honest_node`,
  `mixnetUnlinkability_indistinguishableWithin_of_honest_node`), even against an observer knowing
  `sk` and all `k - 1` corrupt servers.

## Model and scope

All theorems in this module are **algebraic or exact-`PMF` steps** extending `ElGamalMixnet` rather
than full active-adversary cryptographic mixnet protocols:

* `idealVerifyMixHop` and `idealVerifyMixCascade` model sound zero-knowledge proofs of shuffle via
  existential relation membership; concrete Neff or Bayer–Groth NIZK shuffle proofs and active
  adversary robustness are out of scope.
* Boundary checks: `allCorruptMixnet_unlinkability_advantage_one` exhibits an all-corrupt identity
  cascade with exact `Game.advantage = 1`, and an inline `private example` over `ZMod 5` witnesses
  `Game.advantage = 0 < 1` for a 3-server cascade with corrupted endpoints and one honest middle
  server.

## Main definitions

* `Cslib.Crypto.Protocols.ElGamalMixnet.MixServer`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.VerifiableMixnet`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.MixTranscript`: `k`-server mixnet cascade domain records.
* `Cslib.Crypto.Protocols.ElGamalMixnet.mixStep`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.mixCascade`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.composeMixServer`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.composeCascade`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.mkMixTranscript`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.idealVerifyMixHop`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.idealVerifyMixCascade`: deterministic cascade execution,
  composition, transcript construction, and idealized-ZK transcript verification.
* `Cslib.Crypto.Protocols.ElGamalMixnet.mixCascadeDist`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.mixnetUnlinkabilityGame`: exact-`PMF` mixed honest/corrupt
  cascade execution and unlinkability game.

## Main results

* `Cslib.Crypto.Protocols.ElGamalMixnet.mixCascade_eq_mixStep_composeCascade`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.map_dec_mixCascade`: algebraic `k`-server cascade collapse
  and plaintext-multiset preservation.
* `Cslib.Crypto.Protocols.ElGamalMixnet.VerifiableMixnet.idealVerifyMixCascade_transcript`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.idealVerifyMixCascade_preserves_multiset`: idealized-ZK
  transcript verification completeness and soundness.
* `Cslib.Crypto.Protocols.ElGamalMixnet.mixCascadeDist_eq_of_honest_node`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.mixnetUnlinkability_advantage_zero_of_honest_node`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.mixnetUnlinkability_indistinguishableWithin_of_honest_node`:
  exact `0`-advantage honest-node mixnet cascade anonymity steps.

## References

* [D. L. Chaum, *Untraceable Electronic Mail, Return Addresses, and Digital Pseudonyms*,
  CACM 1981][Chaum1981].
-/

public section

namespace Cslib.Crypto.Protocols.ElGamalMixnet

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### `k`-server ElGamal mixnet cascade structures -/

/-- A single ElGamal mix server holding a batch permutation `perm` and fresh re-encryption
randomness `rand`. -/
@[ext]
structure MixServer (q n : ℕ) where
  /-- Secret permutation applied to the `n` input ciphertexts. -/
  perm : Equiv.Perm (Fin n)
  /-- Per-ciphertext fresh ElGamal re-encryption randomness. -/
  rand : Fin n → ZMod q

/-- Identity mix server applying the trivial permutation and zero re-encryption randomness. -/
@[expose] def idMixServer (q n : ℕ) : MixServer q n :=
  ⟨Equiv.refl (Fin n), fun _ => 0⟩

/-- A `k`-server verifiable ElGamal mixnet cascade sharing generator `generator` and public key
`publicKey`. -/
@[ext]
structure VerifiableMixnet (G : Type*) (q n k : ℕ) where
  /-- Group generator `g`. -/
  generator : G
  /-- Mixnet public key `pk`. -/
  publicKey : G
  /-- Ordered cascade of `k` mix servers (`servers 0` mixes first). -/
  servers : Fin k → MixServer q n

/-- Public transcript of a `k`-server mix cascade recording the initial ciphertext batch
(`boards 0`), each intermediate batch, and the final output batch (`boards (Fin.last k)`). -/
@[ext]
structure MixTranscript (G : Type*) (n k : ℕ) where
  /-- Sequence of `k + 1` ciphertext batches along the cascade. -/
  boards : Fin (k + 1) → Fin n → Ciphertext G

section MixnetCascade

variable {q n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Execute one deterministic mix server step via `ElGamalMixnet.shuffle`. -/
@[expose] def mixStep (g pk : G) (s : MixServer q n) (cts : Fin n → Ciphertext G) :
    Fin n → Ciphertext G :=
  shuffle g pk s.perm s.rand cts

/-- Execute a `k`-server mix cascade left-to-right (`servers 0`, then `Fin.tail servers`). -/
@[expose] def mixCascade (g pk : G) : ∀ {k : ℕ},
    (Fin k → MixServer q n) → (Fin n → Ciphertext G) → (Fin n → Ciphertext G)
  | 0, _, cts => cts
  | _ + 1, servers, cts => mixCascade g pk (Fin.tail servers) (mixStep g pk (servers 0) cts)

/-- Execute a `VerifiableMixnet` cascade on an input ciphertext vector. -/
@[expose] def VerifiableMixnet.run {k : ℕ} (M : VerifiableMixnet G q n k)
    (cts : Fin n → Ciphertext G) : Fin n → Ciphertext G :=
  mixCascade M.generator M.publicKey M.servers cts

/-- `mixCascade` with `0` servers is the identity. -/
@[simp, scoped grind =]
theorem mixCascade_zero (g pk : G) (servers : Fin 0 → MixServer q n)
    (cts : Fin n → Ciphertext G) :
    mixCascade g pk servers cts = cts := rfl

/-- `mixCascade` unfolds cleanly at `k + 1` servers. -/
@[simp, scoped grind =]
theorem mixCascade_succ {k : ℕ} (g pk : G) (servers : Fin (k + 1) → MixServer q n)
    (cts : Fin n → Ciphertext G) :
    mixCascade g pk servers cts =
      mixCascade g pk (Fin.tail servers) (mixStep g pk (servers 0) cts) := rfl

/-- Compose two `MixServer` steps (`s₁` followed by `s₂`) into a single equivalent `MixServer`. -/
@[expose] def composeMixServer (s₁ s₂ : MixServer q n) : MixServer q n :=
  ⟨s₂.perm.trans s₁.perm, fun i => s₁.rand (s₂.perm i) + s₂.rand i⟩

/-- Single-step composition matches `ElGamalMixnet.shuffle_shuffle`. -/
@[simp, scoped grind =]
theorem mixStep_mixStep (g pk : G) (s₁ s₂ : MixServer q n) (cts : Fin n → Ciphertext G) :
    mixStep g pk s₂ (mixStep g pk s₁ cts) = mixStep g pk (composeMixServer s₁ s₂) cts :=
  shuffle_shuffle g pk s₁.perm s₂.perm s₁.rand s₂.rand cts

/-- Collapse a `k`-server cascade into a single equivalent `MixServer`. -/
@[expose] def composeCascade : ∀ {k : ℕ}, (Fin k → MixServer q n) → MixServer q n
  | 0, _ => idMixServer q n
  | _ + 1, servers => composeMixServer (servers 0) (composeCascade (Fin.tail servers))

/-- Executing `idMixServer` leaves any ciphertext batch unchanged. -/
@[simp, scoped grind =]
theorem mixStep_idMixServer (g pk : G) (cts : Fin n → Ciphertext G) :
    mixStep g pk (idMixServer q n) cts = cts := by
  funext i
  simp only [mixStep, idMixServer, shuffle, Equiv.refl_apply, reEnc]
  change cts i + ⟨(0 : ZMod q) • g, (0 : ZMod q) • pk + 0⟩ = cts i
  simp only [zero_smul, add_zero]
  exact add_zero (cts i)

/-- Algebraic `k`-server ElGamal cascade composition step (after [Chaum1981], extending
`ElGamalMixnet.shuffle_shuffle`): executing a `k`-server cascade equals executing the single
collapsed server `composeCascade servers`. -/
theorem mixCascade_eq_mixStep_composeCascade : ∀ {k : ℕ} (g pk : G)
    (servers : Fin k → MixServer q n) (cts : Fin n → Ciphertext G),
    mixCascade g pk servers cts = mixStep g pk (composeCascade servers) cts
  | 0, g, pk, _, cts => (mixStep_idMixServer g pk cts).symm
  | _ + 1, g, pk, servers, cts => by
    rw [mixCascade_succ, mixCascade_eq_mixStep_composeCascade g pk (Fin.tail servers),
      mixStep_mixStep]
    rfl

/-- Algebraic `k`-server ElGamal cascade multiset-preservation step (after [Chaum1981], extending
`ElGamalMixnet.map_dec_shuffle`): every `k`-server ElGamal mix cascade preserves the exact
multiset of plaintexts under `pk = sk • g`. -/
theorem map_dec_mixCascade : ∀ {k : ℕ} (g : G) (sk : ZMod q)
    (servers : Fin k → MixServer q n) (cts : Fin n → Ciphertext G),
    (Finset.univ.val.map fun i => dec sk (mixCascade g (sk • g) servers cts i)) =
      Finset.univ.val.map fun i => dec sk (cts i)
  | 0, _, _, _, _ => rfl
  | _ + 1, g, sk, servers, cts => by
    rw [mixCascade_succ, map_dec_mixCascade g sk (Fin.tail servers), mixStep]
    exact map_dec_shuffle g sk (servers 0).perm (servers 0).rand cts

/-- Build the full `MixTranscript` of intermediate batches produced by executing `servers`
sequentially on `cts`. -/
@[expose] def mkMixTranscript (g pk : G) : ∀ {k : ℕ},
    (Fin k → MixServer q n) → (Fin n → Ciphertext G) → MixTranscript G n k
  | 0, _, cts => ⟨fun _ => cts⟩
  | _ + 1, servers, cts =>
    ⟨Fin.cons cts (mkMixTranscript g pk (Fin.tail servers) (mixStep g pk (servers 0) cts)).boards⟩

/-- Build the public `MixTranscript` produced by running `M : VerifiableMixnet G q n k` on `cts`. -/
@[expose] def VerifiableMixnet.transcript {k : ℕ} (M : VerifiableMixnet G q n k)
    (cts : Fin n → Ciphertext G) : MixTranscript G n k :=
  mkMixTranscript M.generator M.publicKey M.servers cts

/-- The initial board of `mkMixTranscript` is `cts`. -/
@[simp, scoped grind =]
theorem mkMixTranscript_boards_zero : ∀ {k : ℕ} (g pk : G) (servers : Fin k → MixServer q n)
    (cts : Fin n → Ciphertext G),
    (mkMixTranscript g pk servers cts).boards 0 = cts
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, _ => rfl

/-- The final board of `mkMixTranscript` equals `mixCascade`. -/
theorem mkMixTranscript_boards_last : ∀ {k : ℕ} (g pk : G) (servers : Fin k → MixServer q n)
    (cts : Fin n → Ciphertext G),
    (mkMixTranscript g pk servers cts).boards (Fin.last k) = mixCascade g pk servers cts
  | 0, _, _, _, _ => rfl
  | k + 1, g, pk, servers, cts => by
    simp only [← Fin.succ_last, mkMixTranscript, Fin.cons_succ, mkMixTranscript_boards_last,
      mixCascade_succ]

/-- The final board of `M.transcript cts` equals `M.run cts`. -/
theorem VerifiableMixnet.transcript_boards_last {k : ℕ} (M : VerifiableMixnet G q n k)
    (cts : Fin n → Ciphertext G) :
    (M.transcript cts).boards (Fin.last k) = M.run cts :=
  mkMixTranscript_boards_last M.generator M.publicKey M.servers cts

/-- Idealized zero-knowledge per-hop shuffle verification: accepts iff there exists a valid
`MixServer q n` witness `(perm, rand)` mapping `inCts` to `outCts` via `mixStep`, without taking
the secret witness as an argument (modeling an idealized sound ZK shuffle relation rather than a
concrete Neff or Bayer–Groth NIZK). -/
@[expose] noncomputable def idealVerifyMixHop (g pk : G) (inCts outCts : Fin n → Ciphertext G) :
    Bool :=
  open scoped Classical in
  decide (∃ s : MixServer q n, outCts = mixStep g pk s inCts)

/-- Idealized zero-knowledge verification of every hop `i : Fin k` in a `k`-server `MixTranscript`,
without taking secret server witnesses as input. -/
@[expose] noncomputable def idealVerifyMixCascade {k : ℕ} (g pk : G) (tr : MixTranscript G n k) :
    Bool :=
  open scoped Classical in
  decide (∀ i : Fin k, idealVerifyMixHop (q := q) g pk (tr.boards i.castSucc) (tr.boards i.succ) =
    true)

/-- Idealized-ZK transcript verification completeness step for `VerifiableMixnet` (using
existential shuffle-witness membership rather than a concrete NIZK): the transcript produced by
`M.transcript cts` passes `idealVerifyMixCascade M.generator M.publicKey`. -/
theorem VerifiableMixnet.idealVerifyMixCascade_transcript {k : ℕ} (M : VerifiableMixnet G q n k)
    (cts : Fin n → Ciphertext G) :
    idealVerifyMixCascade (q := q) M.generator M.publicKey (M.transcript cts) = true := by
  classical
  have hall : ∀ {m : ℕ} (g pk : G) (servers : Fin m → MixServer q n)
      (inCts : Fin n → Ciphertext G) (i : Fin m),
      idealVerifyMixHop (q := q) g pk ((mkMixTranscript g pk servers inCts).boards i.castSucc)
        ((mkMixTranscript g pk servers inCts).boards i.succ) = true := by
    intro m
    induction m with
    | zero => intro _ _ _ _ i; exact Fin.elim0 i
    | succ m ih =>
      intro g pk servers inCts i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [idealVerifyMixHop, mkMixTranscript, Fin.castSucc_zero, Fin.cons_zero,
          Fin.cons_succ, mkMixTranscript_boards_zero, decide_eq_true_eq]
        exact ⟨servers 0, rfl⟩
      · simp only [mkMixTranscript, Fin.castSucc_succ, Fin.cons_succ]
        exact ih g pk (Fin.tail servers) (mixStep g pk (servers 0) inCts) j
  rw [idealVerifyMixCascade, VerifiableMixnet.transcript, decide_eq_true_eq]
  exact hall M.generator M.publicKey M.servers cts

/-- Idealized-ZK cascade transcript soundness step (after [Chaum1981], using existential
shuffle-witness membership rather than a concrete ZK shuffle proof): if every hop in `tr` passes
`idealVerifyMixHop` under `pk = sk • g`, then the final output board `tr.boards (Fin.last k)` has
the exact same multiset of decrypted plaintexts as the input board `tr.boards 0`. -/
theorem idealVerifyMixCascade_preserves_multiset {k : ℕ} (g : G) (sk : ZMod q)
    (tr : MixTranscript G n k)
    (hver : idealVerifyMixCascade (q := q) g (sk • g) tr = true) :
    (Finset.univ.val.map fun i => dec sk (tr.boards (Fin.last k) i)) =
      Finset.univ.val.map fun i => dec sk (tr.boards 0 i) := by
  classical
  have hall : ∀ i : Fin k,
      ∃ s : MixServer q n, tr.boards i.succ = mixStep g (sk • g) s (tr.boards i.castSucc) :=
    fun i => of_decide_eq_true ((of_decide_eq_true hver) i)
  have hstep : ∀ m : ℕ, (hm : m ≤ k) →
      (Finset.univ.val.map fun i => dec sk (tr.boards ⟨m, Nat.lt_succ_of_le hm⟩ i)) =
        Finset.univ.val.map fun i => dec sk (tr.boards 0 i) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm' : m < k := Nat.lt_of_succ_le hm
      obtain ⟨s, hEq⟩ := hall ⟨m, hm'⟩
      have hEq' : tr.boards ⟨m + 1, Nat.lt_succ_of_le hm⟩ =
          mixStep g (sk • g) s (tr.boards ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩) := hEq
      rw [hEq', mixStep, map_dec_shuffle, ih (Nat.le_of_lt hm')]
  exact hstep k le_rfl

/-! ### Exact-`PMF` honest-node mixnet cascade anonymity (`Game.advantage = 0`) -/

variable (q) in
/-- Exact-`PMF` `k`-server mix cascade where servers with `honest i = true` run an honest uniform
ElGamal shuffle (`ElGamalMixnet.shuffleDist`) and corrupted servers (`honest i = false`) run their
fixed adversarial `corrupt i : MixServer q n`. -/
@[expose] noncomputable def mixCascadeDist [NeZero q] (g pk : G) : ∀ {k : ℕ},
    (Fin k → Bool) → (Fin k → MixServer q n) → (Fin n → Ciphertext G) →
    PMF (Fin n → Ciphertext G)
  | 0, _, _, cts => PMF.pure cts
  | _ + 1, honest, corrupt, cts =>
    (if honest 0 then shuffleDist q g pk cts else PMF.pure (mixStep g pk (corrupt 0) cts)).bind
      (mixCascadeDist g pk (Fin.tail honest) (Fin.tail corrupt))

variable (q) in
/-- Canonical `Game`-based mixnet cascade unlinkability experiment. -/
@[expose] noncomputable def mixnetUnlinkabilityGame [NeZero q] {k : ℕ} (g pk : G)
    (honest : Fin k → Bool) (corrupt : Fin k → MixServer q n)
    (cts₀ cts₁ : Fin n → Ciphertext G)
    (distinguisher : (Fin n → Ciphertext G) → Game) (bit : Bool) : Game :=
  (mixCascadeDist q g pk honest corrupt (if bit then cts₁ else cts₀)).bind distinguisher

/-- Exact-`PMF` honest-node ElGamal mixnet cascade invariance step (after [Chaum1981], lifting
`ElGamalMixnet.shuffleDist_eq_of_perm` to `k`-server cascades with at least one honest server; not
a computational active-adversary protocol proof): whenever `c ↦ c • g` is surjective and at least
one server `j : Fin k` is honest (`honest j = true`), any two input ciphertext batches whose
decryptions under `sk` agree up to a permutation `σ` yield identical cascade output laws —
regardless of the `k - 1` corrupt servers and even against an observer knowing `sk`. -/
theorem mixCascadeDist_eq_of_honest_node [NeZero q] : ∀ {k : ℕ} {g : G},
    (Function.Surjective fun c : ZMod q => c • g) → (sk : ZMod q) →
    (honest : Fin k → Bool) → (corrupt : Fin k → MixServer q n) →
    (∃ j : Fin k, honest j = true) →
    ∀ {cts₀ cts₁ : Fin n → Ciphertext G} (σ : Equiv.Perm (Fin n)),
    (∀ i, dec sk (cts₀ i) = dec sk (cts₁ (σ i))) →
    mixCascadeDist q g (sk • g) honest corrupt cts₀ =
      mixCascadeDist q g (sk • g) honest corrupt cts₁
  | 0, _, _, _, _, _, ⟨j, _⟩, _, _, _, _ => Fin.elim0 j
  | k + 1, g, hg, sk, honest, corrupt, ⟨j, hj⟩, cts₀, cts₁, σ, hσ => by
    simp only [mixCascadeDist]
    by_cases h0 : honest 0 = true
    · simp only [h0, ↓reduceIte]
      rw [shuffleDist_eq_of_perm hg sk σ hσ]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      have hjne : j ≠ 0 := fun heq => h0 (heq ▸ hj)
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hjne
      have hhonestTail : ∃ j' : Fin k, Fin.tail honest j' = true := ⟨j', hj⟩
      let π := (corrupt 0).perm
      let σ' : Equiv.Perm (Fin n) := (π.trans σ).trans π.symm
      refine mixCascadeDist_eq_of_honest_node hg sk (Fin.tail honest) (Fin.tail corrupt)
        hhonestTail σ' fun i => ?_
      simp only [mixStep, shuffle, dec_reEnc, σ', π, Equiv.trans_apply, Equiv.apply_symm_apply]
      exact hσ ((corrupt 0).perm i)

/-- Exact-`PMF` honest-node ElGamal mixnet unlinkability step (`Game.advantage = 0`, after
[Chaum1981], not a computational active-adversary protocol proof): whenever at least one server in
a `k`-server cascade is honest and `c ↦ c • g` is surjective, any two plaintext-permuted input
batches have distinguishing advantage `0`. -/
theorem mixnetUnlinkability_advantage_zero_of_honest_node [NeZero q] {k : ℕ} {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g) (sk : ZMod q)
    (honest : Fin k → Bool) (corrupt : Fin k → MixServer q n)
    (hhonest : ∃ j : Fin k, honest j = true)
    {cts₀ cts₁ : Fin n → Ciphertext G} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, dec sk (cts₀ i) = dec sk (cts₁ (σ i)))
    (D : (Fin n → Ciphertext G) → Game) :
    Game.advantage
      (mixnetUnlinkabilityGame q g (sk • g) honest corrupt cts₀ cts₁ D false)
      (mixnetUnlinkabilityGame q g (sk • g) honest corrupt cts₀ cts₁ D true) = 0 := by
  simp only [mixnetUnlinkabilityGame, Bool.false_eq_true, ↓reduceIte]
  rw [mixCascadeDist_eq_of_honest_node hg sk honest corrupt hhonest σ hσ, Game.advantage_self]

/-- Exact-`PMF` honest-node `Game.IndistinguishableWithin` mixnet cascade anonymity step (`ε = 0`,
after [Chaum1981]) over any security-parameter-indexed family of groups and cascades containing at
least one honest server. -/
theorem mixnetUnlinkability_indistinguishableWithin_of_honest_node (qF nF kF : ℕ → ℕ)
    (GF : ℕ → Type*) (gF : ∀ m, GF m) (skF : ∀ m, ZMod (qF m))
    [∀ m, NeZero (qF m)] [∀ m, AddCommGroup (GF m)] [∀ m, Module (ZMod (qF m)) (GF m)]
    (honestF : ∀ m, Fin (kF m) → Bool)
    (corruptF : ∀ m, Fin (kF m) → MixServer (qF m) (nF m))
    (cts₀ cts₁ : ∀ m, Fin (nF m) → Ciphertext (GF m))
    (hg : ∀ m, Function.Surjective fun c : ZMod (qF m) => c • gF m)
    (hhonest : ∀ m, ∃ j : Fin (kF m), honestF m j = true)
    (hperm : ∀ m, ∃ σ : Equiv.Perm (Fin (nF m)),
      ∀ i, dec (skF m) (cts₀ m i) = dec (skF m) (cts₁ m (σ i)))
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ m, (Fin (nF m) → Ciphertext (GF m)) → Game) :
    Game.IndistinguishableWithin
      (fun A m => mixnetUnlinkabilityGame (qF m) (gF m) (skF m • gF m)
        (honestF m) (corruptF m) (cts₀ m) (cts₁ m) (D A m) false)
      (fun A m => mixnetUnlinkabilityGame (qF m) (gF m) (skF m • gF m)
        (honestF m) (corruptF m) (cts₀ m) (cts₁ m) (D A m) true)
      Within (fun _ _ => 0) := by
  intro m _ A _
  obtain ⟨σ, hσ⟩ := hperm m
  exact (mixnetUnlinkability_advantage_zero_of_honest_node (hg m) (skF m) (honestF m) (corruptF m)
    (hhonest m) σ hσ (D A m)).le

end MixnetCascade

/-! ### Boundary attack witness and inline `ZMod 5` non-vacuity check -/

section Witnesses

/-- Boundary attack witness for an all-corrupt identity mixnet cascade (`Game.advantage = 1`): when
no server in a `k`-server cascade is honest (`honest := fun _ => false`) and every server applies
`idMixServer`, swapping two ciphertexts with distinct plaintexts `m₀ ≠ m₁` breaks
`mixnetUnlinkabilityGame` with exact advantage `1`. -/
theorem allCorruptMixnet_unlinkability_advantage_one {q k : ℕ} [NeZero q] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] (g : G) (sk : ZMod q)
    {m₀ m₁ : G} (hne : m₀ ≠ m₁) :
    let ct₀ := enc g (sk • g) m₀ (0 : ZMod q)
    let ct₁ := enc g (sk • g) m₁ (0 : ZMod q)
    let D : (Fin 2 → Ciphertext G) → Game :=
      fun out => PMF.pure (decide (dec sk (out 0) = m₀))
    Game.advantage
      (mixnetUnlinkabilityGame q g (sk • g) (fun _ : Fin k => false)
        (fun _ => idMixServer q 2) ![ct₀, ct₁] ![ct₁, ct₀] D false)
      (mixnetUnlinkabilityGame q g (sk • g) (fun _ : Fin k => false)
        (fun _ => idMixServer q 2) ![ct₀, ct₁] ![ct₁, ct₀] D true) = 1 := by
  intro ct₀ ct₁ D
  have hAllFalse : ∀ m (cts : Fin 2 → Ciphertext G),
      mixCascadeDist q g (sk • g) (fun _ : Fin m => false) (fun _ => idMixServer q 2) cts =
        PMF.pure cts := by
    intro m
    induction m with
    | zero => intro cts; rfl
    | succ m ih =>
      intro cts
      simp only [mixCascadeDist, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, mixStep_idMixServer]
      exact ih cts
  simp only [mixnetUnlinkabilityGame, Bool.false_eq_true, ↓reduceIte, hAllFalse, PMF.pure_bind,
    D, Matrix.cons_val_zero, ct₀, ct₁, dec_enc, decide_true, decide_eq_false hne.symm]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

-- Concrete `ZMod 5` non-vacuity check for a 3-server cascade with corrupted endpoints and one
-- honest middle server (`honest := ![false, true, false]`), achieving `Game.advantage = 0 < 1`.
private example (corrupt : Fin 3 → MixServer 5 2)
    (D : (Fin 2 → Ciphertext (ZMod 5)) → Game) :
    let ct₀ := enc (1 : ZMod 5) ((3 : ZMod 5) • (1 : ZMod 5)) (0 : ZMod 5) (0 : ZMod 5)
    let ct₁ := enc (1 : ZMod 5) ((3 : ZMod 5) • (1 : ZMod 5)) (1 : ZMod 5) (0 : ZMod 5)
    Game.advantage
      (mixnetUnlinkabilityGame 5 (1 : ZMod 5) ((3 : ZMod 5) • (1 : ZMod 5))
        ![false, true, false] corrupt ![ct₀, ct₁] ![ct₁, ct₀] D false)
      (mixnetUnlinkabilityGame 5 (1 : ZMod 5) ((3 : ZMod 5) • (1 : ZMod 5))
        ![false, true, false] corrupt ![ct₀, ct₁] ![ct₁, ct₀] D true) < 1 := by
  intro ct₀ ct₁
  have hg : Function.Surjective fun c : ZMod 5 => c • (1 : ZMod 5) :=
    fun y => ⟨y, by simp only [smul_eq_mul, mul_one]⟩
  have hhonest : ∃ j : Fin 3, (![false, true, false] : Fin 3 → Bool) j = true := ⟨1, rfl⟩
  have hperm : ∀ i : Fin 2,
      dec (3 : ZMod 5) ((![ct₀, ct₁] : Fin 2 → _) i) =
        dec (3 : ZMod 5) ((![ct₁, ct₀] : Fin 2 → _) (Equiv.swap (0 : Fin 2) 1 i)) := by
    intro i; fin_cases i <;> rfl
  rw [mixnetUnlinkability_advantage_zero_of_honest_node hg (3 : ZMod 5) ![false, true, false]
    corrupt hhonest (Equiv.swap (0 : Fin 2) 1) hperm D]
  exact zero_lt_one

end Witnesses

end Cslib.Crypto.Protocols.ElGamalMixnet
