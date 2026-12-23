/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Kilian
import CslibFrontier.Computability.Complexity.Classes.SharpP.Probability
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Rewinding.Consistency
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Computational soundness of Kilian's protocol

A cheating prover for Kilian's protocol (`KilianProver`) is a two-stage program, as in
`CommitmentReceiver`: on the security parameter `n` and the hash key `k` it outputs a statement
`x`, a root and a saved state; on the state and the verifier's random strings it outputs the
openings. It chooses `x` after seeing the key. The soundness experiment (`kilianSoundnessGame`)
accepts when `x ∉ L` and the verifier accepts; membership in `L` is decided classically, and no
reduction ever decides it. Kilian's protocol is computationally sound (`KilianSound`) when every
uniform strict PPT cheating prover wins with negligible probability.

**The reduction.** `kilianBindingAdversary P` runs the first stage of `P` once and the second stage
twice, on independent challenges, and outputs the first pair of openings, one from each run, of a
common position to different bits (`kilianBindingOutput`). When both runs are accepted, these are
two accepted openings of one position of one root to different one-bit leaves
(`merkleBreaksBinding_kilianBindingOutput`): a break of `MerklePositionBinding` with the leaf space
of one-bit words. The reduction is strict PPT (`isPPT_kilianBindingAdversary`).

**The exact bound** (`succProbability_kilianSoundnessGame_le`). If every statement that `P` can
output at parameter `n` has a compact table of at most `M` entries, then

`Pr[x ∉ L ∧ accept] ≤ 2⁻ⁿ + M · √Adv^bind(kilianBindingAdversary P, n)`.

The proof is `Cslib.Probability.Rewinding.le_add_mul_sqrt_disagreement`: at each saved state, a
run that accepts while its opened bits agree with a fixed table makes the PCP verifier accept the
proof spelled by that table on all `n` independent random strings, which happens with
probability at most `2⁻ⁿ` when `x ∉ L` (`IsPCPVerifier.sound`); otherwise two runs disagree.
Composing with `succProbability_merkleBindingGame_le` bounds the advantage by that of the collision
finder `merkleCollisionFinder H (kilianBindingAdversary P)`, for a hash whose digests have the
length of the key.

**Asymptotics.** For a polynomial-time PCP verifier for `L` with `O(log n)` random bits and a
`HashFamily H`, every efficient prover outputs statements of polynomial length, so `M` is
polynomial, and Kilian's protocol is computationally sound (`HashFamily.kilianSound`), while the
generated verifier input—and hence verifier time and space—is polynomial in `n`
(`length_kilianVerifierInput_of_isPPT_le`, `computableInTimeAndSpace_kilianVerify_of_isPPT`). With
the PCP theorem, every NP relation has such a verifier together with a polynomial-time honest
witness compiler (`CslibFrontier.Crypto.Computational.Kilian.NP`).

**Relation to [BarakGoldreich2001].** Construction 3.4 is analysed there in Lemma 3.5 as a weak
proof of knowledge against non-uniform provers, with a reverse-sampling extractor for oracles of
superpolynomial length. Here statements and tables have polynomial length, adversaries are uniform
(as in `CollisionResistant`), and the bound is computational soundness with an explicit loss; the
statement and its constants are our own packaging. Succinctness accounting (communication and
verifier time) is in `CslibFrontier.Crypto.Computational.Kilian.Succinct`.

## Main definitions

* `Cslib.Crypto.KilianProver`, `Cslib.Crypto.KilianProver.IsPPT`: cheating provers.
* `Cslib.Crypto.KilianMessage`, `Cslib.Crypto.KilianCommitment`: a cheating prover's first message
  and its commitment, with their encodings `encKilianMessage` and `encKilianCommitment`.
* `Cslib.Crypto.kilianSoundnessGame`, `Cslib.Crypto.KilianSound`: the soundness experiment and
  computational soundness.
* `Cslib.Crypto.kilianOpenings`, `Cslib.Crypto.kilianConflict`, `Cslib.Crypto.kilianBindingOutput`,
  `Cslib.Crypto.kilianBindingAdversary`: the reduction to position binding.
* `Cslib.Crypto.kilianProof`: the PCP proof spelled by a compact position table.

## Main results

* `Cslib.Crypto.merkleBreaksBinding_kilianBindingOutput`: two accepted runs that open a position
  to different bits give a binding break.
* `Cslib.Crypto.accepts_kilianProof`: an accepted response consistent with a position table makes
  the PCP verifier accept `kilianProof`.
* `Cslib.Crypto.toOuterMeasure_kilianChallenges_accepts_le`: a fixed proof of a false statement
  passes `m` independent PCP repetitions with probability at most `(1 / 2) ^ m`; Micali's
  Fiat–Shamir bound uses it too.
* `Cslib.Crypto.succProbability_kilianSoundnessGame_le`: the exact soundness bound.
* `Cslib.Crypto.isPPT_kilianBindingAdversary`: the reduction is efficient.
* `Cslib.Crypto.succProbability_kilianSoundnessGame_le_collision`: the same bound in terms of
  collision finding.
* `Cslib.Crypto.HashFamily.kilianSound`: computational soundness from collision resistance.
* `Cslib.Crypto.length_kilianVerifierInput_of_isPPT_le`,
  `Cslib.Crypto.computableInTimeAndSpace_kilianVerify_of_isPPT`: polynomial-in-`n` verifier input
  and machine runtime bounds against any uniform strict PPT cheating prover.

## References

* [J. Kilian, *A note on efficient zero-knowledge proofs and arguments*][Kilian1992]
* [B. Barak, O. Goldreich, *Universal Arguments and their Applications*][BarakGoldreich2001],
  Construction 3.4 and Lemma 3.5.
-/

@[expose] public section

namespace Cslib.Crypto

open Complexity Probability Turing.MultiTapeTM

variable {α : Type} (H : List Bool → List Bool → List Bool) (V : PCPVerifier α)

/-! ### Cheating provers and the soundness experiment -/

/-- A cheating prover's first message: the statement it chose and the root it committed to. -/
structure KilianMessage (α : Type) where
  /-- The statement. -/
  stmt : α
  /-- The committed Merkle root. -/
  root : List Bool

/-- A cheating prover's commitment: its first message and the state it saves for the second
stage. -/
structure KilianCommitment (α : Type) extends KilianMessage α where
  /-- The saved state. -/
  state : List Bool

/-- The encoding of a first message: the framed statement, then the root. -/
enc_structure encKilianMessage (enc : α ↪ List Bool) : KilianMessage α where
  stmt : enc, root : encBits

/-- The encoding of a commitment: the first message as one framed word, then the state. -/
enc_structure encKilianCommitment (enc : α ↪ List Bool) : KilianCommitment α where
  toKilianMessage : (encKilianMessage enc), state : encBits

/-- A cheating prover for Kilian's protocol. The first stage `commit n k` receives the unary
security parameter and the hash key, and outputs a statement, a root and a saved state; the second
stage `answer n state ρs` receives the saved state and the verifier's random strings, and outputs
the openings. -/
structure KilianProver (α : Type) where
  /-- First stage: output the statement, the root and the saved state. -/
  commit : ℕ → List Bool → ProbComp (KilianCommitment α)
  /-- Second stage: answer the random strings `ρs` from the saved `state`. -/
  answer : ℕ → List Bool → List (List Bool) → ProbComp KilianResponse

/-- A cheating prover is strict PPT if both stages run in polynomial time in their full encoded
inputs, the saved state and the random strings included. -/
structure KilianProver.IsPPT (enc : α ↪ List Bool) (P : KilianProver α) : Prop where
  /-- The first stage is a strict PPT family from `(n, k)` to the commitment. -/
  commit : Probability.IsPPT (encKilianCommitment enc) P.commit
  /-- The second stage is strict PPT on `(n, state, ρs)`. -/
  answer : IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) encKilianResponse
    (fun ⟨n, state, ρs⟩ => P.answer n state ρs)

open Classical in
/-- The soundness experiment of Kilian's protocol against `P` at security parameter `n`: the
verifier samples a key, `P` chooses a statement and a root, the verifier samples its challenges,
`P` answers, and `P` wins when the statement is outside `L` and the verifier accepts. -/
noncomputable def kilianSoundnessGame (L : Set α) (P : KilianProver α) (n : ℕ) :
    ProbComp Bool := do
  let k ← BitString.sampleList n
  let c ← P.commit n k
  let ρs ← kilianChallenges V n c.stmt
  let response ← P.answer n c.state ρs
  return (decide (c.stmt ∉ L) && kilianVerify H V k c.stmt c.root ρs response)

/-- **Computational soundness** of Kilian's protocol for `L`: every uniform strict PPT cheating
prover, which may choose its statement after seeing the hash key, convinces the verifier of a
statement outside `L` with negligible probability. -/
def KilianSound (enc : α ↪ List Bool) (L : Set α) : Prop :=
  ∀ P : KilianProver α, P.IsPPT enc →
    Negligible fun n => Game.succProbability (ProbComp.eval (kilianSoundnessGame H V L P n))

/-! ### The reduction to position binding -/

/-- The openings of a response, each with the PCP address it opens. -/
def kilianOpenings (x : α) (ρs : List (List Bool)) (response : KilianResponse) :
    List (ℕ × MerkleOpening Bool) :=
  (ρs.zip response).flatMap fun (ρ, answers) => (V.queries (x, ρ)).zip answers

/-- The first pair of openings, one from each list, of a common position to different bits. -/
def kilianConflict (x : α) (openings₁ openings₂ : List (ℕ × MerkleOpening Bool)) :
    Option ((ℕ × MerkleOpening Bool) × (ℕ × MerkleOpening Bool)) :=
  (openings₁.flatMap fun o₁ => openings₂.map fun o₂ => (o₁, o₂)).find?
    fun ((a₁, o₁), (a₂, o₂)) =>
      kilianPosition V x a₁ == kilianPosition V x a₂ && o₁.leaf != o₂.leaf

/-- The binding adversary's output from two lists of openings against `root`: the conflicting
pair found by `kilianConflict`, as two openings of its position with one-bit leaves. -/
def kilianBindingOutput (x : α) (root : List Bool)
    (openings₁ openings₂ : List (ℕ × MerkleOpening Bool)) : MerkleBindingOutput :=
  (kilianConflict V x openings₁ openings₂).elim
    { root, position := 0, first := ⟨[], []⟩, second := ⟨[], []⟩ }
    fun ((a, o₁), (_, o₂)) =>
      { root, position := kilianPosition V x a, first := ⟨[o₁.leaf], o₁.path⟩,
        second := ⟨[o₂.leaf], o₂.path⟩ }

/-- The position-binding adversary built from a cheating prover: run its first stage once and its
second stage on two independent challenges, and output a conflicting pair of openings. -/
noncomputable def kilianBindingAdversary (P : KilianProver α) : MerkleBindingAdversary :=
  fun n k => do
    let c ← P.commit n k
    let ρs₁ ← kilianChallenges V n c.stmt
    let response₁ ← P.answer n c.state ρs₁
    let ρs₂ ← kilianChallenges V n c.stmt
    let response₂ ← P.answer n c.state ρs₂
    return kilianBindingOutput V c.stmt c.root (kilianOpenings V c.stmt ρs₁ response₁)
      (kilianOpenings V c.stmt ρs₂ response₂)

variable {H V}

/-- Every opening of an accepted response passes `merkleVerify` at its position. -/
theorem merkleVerify_of_mem_kilianOpenings {k : List Bool} {x : α} {root : List Bool}
    {ρs : List (List Bool)} {response : KilianResponse}
    (h : kilianVerify H V k x root ρs response = true) {a : ℕ} {o : MerkleOpening Bool}
    (ho : (a, o) ∈ kilianOpenings V x ρs response) :
    merkleVerify H k (kilianDepth V x) root (kilianPosition V x a) [o.leaf] o.path = true := by
  simp only [kilianVerify, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  simp only [kilianOpenings, List.mem_flatMap] at ho
  obtain ⟨⟨ρ, answers⟩, hmem, ho⟩ := ho
  have hc := h.2 _ hmem
  simp only [kilianCheck, MerkleOpening.verify, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    at hc
  exact hc.1.2 _ ho

/-- **Two accepted runs that disagree break position binding**: if two responses against one root
are accepted and open some common position to different bits, the binding adversary's output
breaks binding, with the leaf space of one-bit words. -/
theorem merkleBreaksBinding_kilianBindingOutput {n : ℕ} {k : List Bool} {x : α} {root : List Bool}
    {ρs₁ ρs₂ : List (List Bool)} {response₁ response₂ : KilianResponse}
    (h₁ : kilianVerify H V k x root ρs₁ response₁ = true)
    (h₂ : kilianVerify H V k x root ρs₂ response₂ = true) {a₁ a₂ : ℕ} {o₁ o₂ : MerkleOpening Bool}
    (ho₁ : (a₁, o₁) ∈ kilianOpenings V x ρs₁ response₁)
    (ho₂ : (a₂, o₂) ∈ kilianOpenings V x ρs₂ response₂)
    (hpos : kilianPosition V x a₁ = kilianPosition V x a₂) (hb : o₁.leaf ≠ o₂.leaf) :
    merkleBreaksBinding H (fun _ leaf => leaf.length == 1) n k
      (kilianBindingOutput V x root (kilianOpenings V x ρs₁ response₁)
        (kilianOpenings V x ρs₂ response₂)) = true := by
  set openings₁ := kilianOpenings V x ρs₁ response₁
  set openings₂ := kilianOpenings V x ρs₂ response₂
  have hsome : (kilianConflict V x openings₁ openings₂).isSome = true := by
    refine List.find?_isSome.mpr ⟨((a₁, o₁), (a₂, o₂)),
      List.mem_flatMap.mpr ⟨_, ho₁, List.mem_map.mpr ⟨_, ho₂, rfl⟩⟩, ?_⟩
    simpa [hpos] using hb
  obtain ⟨⟨p₁, p₂⟩, hfind⟩ := Option.isSome_iff_exists.mp hsome
  have hp := List.find?_some hfind
  obtain ⟨⟨c₁, o₁'⟩, hq₁, hq⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hfind)
  obtain ⟨⟨c₂, o₂'⟩, hq₂, hqeq⟩ := List.mem_map.mp hq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqeq
  have v₁ := merkleVerify_of_mem_kilianOpenings h₁ hq₁
  have v₂ := merkleVerify_of_mem_kilianOpenings h₂ hq₂
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at hp
  rw [kilianBindingOutput, hfind]
  have hlen : o₁'.path.length = kilianDepth V x := (merkleVerify_eq_true_iff.mp v₁).1
  simp only [Option.elim, merkleBreaksBinding, MerkleOpening.verify_id, hlen, Bool.and_eq_true,
    bne_iff_ne, ne_eq, List.cons.injEq, and_true, List.length_singleton, beq_self_eq_true,
    true_and]
  exact ⟨⟨v₁, hp.1 ▸ v₂⟩, hp.2⟩

/-! ### Acceptance with a consistent table -/

/-- The PCP proof spelled by a table `π` of the positions of `x`: the bit at address `a` is the
table's bit at the position of `a`. Only addresses up to the sum of the address table are
spelled; the others are never queried. -/
def kilianProof (V : PCPVerifier α) (x : α) (π : ℕ → Bool) : List Bool :=
  (List.range ((V.queryTable x).sum + 1)).map fun a => π (kilianPosition V x a)

/-- Opened positions lie inside the compact table. -/
private theorem kilianPosition_lt_of_mem_kilianOpenings {x : α} {ρs : List (List Bool)}
    {response : KilianResponse} (hρs : ∀ ρ ∈ ρs, ρ.length = V.coins x)
    {o : ℕ × MerkleOpening Bool} (ho : o ∈ kilianOpenings V x ρs response) :
    kilianPosition V x o.1 < (V.queryTable x).length := by
  simp only [kilianOpenings, List.mem_flatMap] at ho
  obtain ⟨⟨ρ, answers⟩, hmem, ho⟩ := ho
  exact kilianPosition_lt (hρs ρ (List.of_mem_zip hmem).1) (List.of_mem_zip ho).1

/-- An accepted response whose opened bits agree with the table `π` makes the PCP verifier accept
the proof spelled by `π` on every random string of the right length. -/
theorem accepts_kilianProof {k : List Bool} {x : α} {root : List Bool}
    {ρs : List (List Bool)} {response : KilianResponse}
    (h : kilianVerify H V k x root ρs response = true) {π : ℕ → Bool}
    (hcons : ∀ o ∈ kilianOpenings V x ρs response, o.2.leaf = π (kilianPosition V x o.1))
    {ρ : List Bool} (hρ : ρ ∈ ρs) (hlen : ρ.length = V.coins x) :
    V.accepts x (kilianProof V x π) ρ = true := by
  simp only [kilianVerify, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
  have hi' : i < response.length := h.1 ▸ hi
  have hmem : (ρs[i], response[i]) ∈ ρs.zip response :=
    List.mem_iff_getElem.mpr ⟨i, by simp [hi, hi'], by simp⟩
  have hc := h.2 _ hmem
  simp only [kilianCheck, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hlenA, -⟩, hverdict⟩ := hc
  unfold PCPVerifier.accepts PCPVerifier.answers
  convert hverdict using 3
  refine List.ext_getElem (by simp [hlenA]) fun m h₁ h₂ => ?_
  have hmq : m < (V.queries (x, ρs[i])).length := by simpa using h₁
  have hm : m < response[i].length := by simpa using h₂
  simp only [List.getElem_map]
  set q := (V.queries (x, ρs[i]))[m]
  have hzip : (q, response[i][m]) ∈ (V.queries (x, ρs[i])).zip response[i] :=
    List.mem_iff_getElem.mpr ⟨m, by simp [hmq, hm], by simp [q]⟩
  have hopen : (q, response[i][m]) ∈ kilianOpenings V x ρs response :=
    List.mem_flatMap.mpr ⟨_, hmem, hzip⟩
  rw [hcons _ hopen]
  have hq := V.mem_queryTable hlen (List.getElem_mem hmq)
  have hlt : q < (V.queryTable x).sum + 1 := Nat.lt_succ_of_le (List.le_sum_of_mem hq)
  simp [kilianProof, List.getD_eq_getElem?_getD, hlt]


/-! ### The exact bound -/

variable (H V)

/-- The first stage of the soundness experiment: the key and the prover's commitment. -/
private noncomputable def kilianFirst (P : KilianProver α) (n : ℕ) :
    PMF (List Bool × KilianCommitment α) :=
  ProbComp.eval do
    let k ← BitString.sampleList n
    let c ← P.commit n k
    return (k, c)

/-- The second stage of the soundness experiment from a saved first stage: the challenges and the
prover's response. -/
private noncomputable def kilianRun (P : KilianProver α) (n : ℕ)
    (s : List Bool × KilianCommitment α) : PMF (List (List Bool) × KilianResponse) :=
  ProbComp.eval do
    let ρs ← kilianChallenges V n s.2.stmt
    let response ← P.answer n s.2.state ρs
    return (ρs, response)

open Classical in
/-- The prover wins a run: the statement is outside `L` and the verifier accepts. -/
private noncomputable def kilianWins (L : Set α) (s : List Bool × KilianCommitment α)
    (r : List (List Bool) × KilianResponse) : Bool :=
  decide (s.2.stmt ∉ L) && kilianVerify H V s.1 s.2.stmt s.2.root r.1 r.2

/-- A run opens position `j` to the bit `b`. -/
private def kilianOpens (s : List Bool × KilianCommitment α)
    (r : List (List Bool) × KilianResponse) (j : ℕ) (b : Bool) : Bool :=
  (kilianOpenings V s.2.stmt r.1 r.2).any fun o =>
    kilianPosition V s.2.stmt o.1 == j && o.2.leaf == b

private theorem eval_kilianSoundnessGame (L : Set α) (P : KilianProver α) (n : ℕ) :
    ProbComp.eval (kilianSoundnessGame H V L P n) =
      Rewinding.acceptance (kilianFirst P n) (kilianRun V P n) (kilianWins H V L) := by
  simp only [kilianSoundnessGame, Rewinding.acceptance, kilianFirst, kilianRun, kilianWins,
    ProbComp.eval_bind, ProbComp.eval_pure, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]

private theorem disagreement_le_merkleBindingGame (L : Set α) (P : KilianProver α) (n M : ℕ) :
    Rewinding.disagreement (kilianFirst P n) (kilianRun V P n) (kilianWins H V L)
        (kilianOpens V) M true ≤
      ProbComp.eval
        (merkleBindingGame H (fun _ leaf => leaf.length == 1) (kilianBindingAdversary V P) n)
        true := by
  simp only [Rewinding.disagreement, merkleBindingGame, kilianBindingAdversary, kilianFirst,
    kilianRun, ProbComp.eval_bind, ProbComp.eval_pure, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun k _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun ρs₁ _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun response₁ _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun ρs₂ _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun response₂ _ => ?_
  cases hE : (kilianWins H V L (k, out) (ρs₁, response₁) &&
      kilianWins H V L (k, out) (ρs₂, response₂) && (List.range M).any fun j =>
        kilianOpens V (k, out) (ρs₁, response₁) j false &&
          kilianOpens V (k, out) (ρs₂, response₂) j true)
  · simp
  · simp only [kilianWins, kilianOpens, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      beq_iff_eq] at hE
    obtain ⟨⟨⟨-, h₁⟩, -, h₂⟩, j, -, ⟨⟨a₁, o₁⟩, ho₁, hj₁, hb₁⟩,
      ⟨⟨a₂, o₂⟩, ho₂, hj₂, hb₂⟩⟩ := hE
    dsimp only at hb₁ hb₂
    rw [merkleBreaksBinding_kilianBindingOutput h₁ h₂ ho₁ ho₂ (hj₁.trans hj₂.symm)
      (by simp [hb₁, hb₂])]

variable {H V}

private theorem mem_support_kilianFirst {P : KilianProver α} {n : ℕ}
    {s : List Bool × KilianCommitment α} (hs : s ∈ (kilianFirst P n).support) :
    s.1.length = n ∧ s.2 ∈ (ProbComp.eval (P.commit n s.1)).support := by
  supp_cases hs [kilianFirst, BitString.eval_sampleList] with ⟨k, hk, out, hout, rfl⟩
  exact ⟨BitString.length_of_mem_support_uniformList hk, hout⟩

private theorem length_of_mem_support_kilianRun {P : KilianProver α} {n : ℕ}
    {s : List Bool × KilianCommitment α} {r : List (List Bool) × KilianResponse}
    (hr : r ∈ (kilianRun V P n s).support) : ∀ ρ ∈ r.1, ρ.length = V.coins s.2.stmt := by
  supp_cases hr [kilianRun] with ⟨ρs, hρs, response, -, rfl⟩
  rw [kilianChallenges, ProbComp.mem_support_replicate_iff] at hρs
  intro ρ hρ
  exact BitString.length_of_mem_support_uniformList (by simpa using hρs.2 ρ hρ)

private theorem map_fst_kilianRun (P : KilianProver α) (n : ℕ)
    (s : List Bool × KilianCommitment α) :
    (kilianRun V P n s).map Prod.fst = ProbComp.eval (kilianChallenges V n s.2.stmt) := by
  simp only [kilianRun, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
    PMF.bind_const, PMF.bind_pure]

variable (V) in
/-- One PCP repetition accepts a fixed candidate proof `π` of a statement `x` with soundness
bound `2 * V.acceptCount x π ≤ 2 ^ V.coins x` with probability at most `1 / 2` in `ℝ≥0∞`. -/
theorem toOuterMeasure_sampleList_accepts_le {x : α} {π : List Bool}
    (hsound : 2 * V.acceptCount x π ≤ 2 ^ V.coins x) :
    (ProbComp.eval (BitString.sampleList (V.coins x))).toOuterMeasure
      {ρ | V.accepts x π ρ = true} ≤ 1 / 2 := by
  rw [BitString.eval_sampleList,
    ← Cslib.Probability.PMF.map_apply_eq_toOuterMeasure _ (fun ρ => V.accepts x π ρ) true,
    uniformList_acceptCount (V := fun p : Unit × List Bool => V.accepts x π p.2) () (V.coins x),
    ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by finiteness))]
  calc (V.acceptCount x π : ENNReal)
      = 1 / 2 * (2 * (V.acceptCount x π : ENNReal)) := by
        rw [← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 1 / 2 * (2 : ENNReal) ^ V.coins x := by
        gcongr
        exact_mod_cast hsound

variable (V) in
/-- Across `m` independent PCP challenge strings `kilianChallenges V m x`, a fixed candidate proof
`π` for `x` with per-repetition soundness error `≤ 1 / 2` is accepted on all `m` repetitions with
probability at most `(1 / 2) ^ m`. -/
theorem toOuterMeasure_kilianChallenges_accepts_le (m : ℕ) {x : α} {π : List Bool}
    (hsound : 2 * V.acceptCount x π ≤ 2 ^ V.coins x) :
    (ProbComp.eval (kilianChallenges V m x)).toOuterMeasure
      {ρs | ∀ ρ ∈ ρs, V.accepts x π ρ = true} ≤ (1 / 2) ^ m := by
  rw [kilianChallenges, ProbComp.toOuterMeasure_replicate_forall]
  exact pow_le_pow_left (toOuterMeasure_sampleList_accepts_le V hsound) m

/-- **Exact soundness of Kilian's protocol.** For a PCP verifier whose soundness error on
statements outside `L` is at most one half per repetition, and a cheating prover `P` all of whose
statements at parameter `n` have compact tables of at most `M` entries,
`Pr[x ∉ L ∧ accept] ≤ 2⁻ⁿ + M · √Adv^bind(kilianBindingAdversary P, n)`. The proof is
original packaging (see the module documentation); it makes no efficiency assumption. -/
theorem succProbability_kilianSoundnessGame_le (L : Set α) (P : KilianProver α) (n M : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    (hM : ∀ k : List Bool, k.length = n → ∀ c ∈ (ProbComp.eval (P.commit n k)).support,
      (V.queryTable c.stmt).length ≤ M) :
    Game.succProbability (ProbComp.eval (kilianSoundnessGame H V L P n)) ≤
      (1 / 2) ^ n + M * NNReal.sqrt (Game.succProbability (ProbComp.eval (merkleBindingGame H
        (fun _ leaf => leaf.length == 1) (kilianBindingAdversary V P) n))) := by
  have hcore := Rewinding.le_add_mul_sqrt_disagreement (kilianFirst P n) (kilianRun V P n)
    (kilianWins H V L) (kilianOpens V) M (ε := (1 / 2) ^ n) ?hpos ?hcons
  case hpos =>
    intro s hs r hr j b hwin hopen
    obtain ⟨hk, hout⟩ := mem_support_kilianFirst hs
    simp only [kilianOpens, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hopen
    obtain ⟨o, ho, rfl, -⟩ := hopen
    exact (kilianPosition_lt_of_mem_kilianOpenings (length_of_mem_support_kilianRun hr)
      ho).trans_le (hM _ hk _ hout)
  case hcons =>
    intro s hs π
    by_cases hx : s.2.stmt ∈ L
    · have hempty : {r | kilianWins H V L s r = true ∧
          ∀ j b, kilianOpens V s r j b = true → b = π j} = ∅ := by
        ext r
        simp [kilianWins, hx]
      rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
    · have hsub : (kilianRun V P n s).toOuterMeasure {r | kilianWins H V L s r = true ∧
          ∀ j b, kilianOpens V s r j b = true → b = π j} ≤
          (kilianRun V P n s).toOuterMeasure (Prod.fst ⁻¹'
            {ρs | ∀ ρ ∈ ρs, V.accepts s.2.stmt (kilianProof V s.2.stmt π) ρ = true}) := by
        refine PMF.toOuterMeasure_mono _ fun r ⟨⟨hwin, hcons⟩, hr⟩ => ?_
        simp only [kilianWins, Bool.and_eq_true] at hwin
        intro ρ hρ
        refine accepts_kilianProof hwin.2 (fun o ho => ?_) hρ
          (length_of_mem_support_kilianRun hr ρ hρ)
        exact hcons (kilianPosition V s.2.stmt o.1) o.2.leaf
          (List.any_eq_true.mpr ⟨o, ho, by simp⟩)
      rw [← PMF.toOuterMeasure_map_apply, map_fst_kilianRun] at hsub
      refine (ENNReal.toReal_mono (by simp) (hsub.trans
        (toOuterMeasure_kilianChallenges_accepts_le V n (hsound _ hx _)))).trans_eq ?_
      simp
  rw [eval_kilianSoundnessGame] at *
  have hdis := disagreement_le_merkleBindingGame H V L P n M
  rw [← NNReal.coe_le_coe]
  simp only [Game.succProbability, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_natCast, Real.coe_sqrt, ENNReal.coe_toNNReal_eq_toReal, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat]
  refine hcore.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hdis)) (Nat.cast_nonneg _)))

/-! ### The reduction is efficient -/

section Efficiency

variable {enc : α ↪ List Bool} {c : ℕ}

/-- A PCP address paired with its opening, as in `kilianOpenings`. -/
private abbrev AddressedOpening := ℕ × MerkleOpening Bool

/-- The encoding of an opening together with its address. -/
private abbrev encAddressed : AddressedOpening ↪ List Bool := encProd encNat encKilianOpening

/-- Polynomial-time opening-extraction helper `kilianOpenings` for any poly-time PCP verifier
`V`. -/
theorem computableInPolyTime_kilianOpenings (hV : V.PolyTime enc) :
    ComputableInPolyTime
      (fun p : α × List (List Bool) × KilianResponse => kilianOpenings V p.1 p.2.1 p.2.2)
      (encProd enc (encProd (encList encBits) encKilianResponse))
      (encList (encProd encNat encKilianOpening)) := by
  have _ := hV.queries
  realize_ppt [kilianOpenings]

private theorem computableInPolyTime_kilianBindingOutput (hV : V.PolyTime enc)
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    ComputableInPolyTime
      (fun p : (α × List Bool) × List AddressedOpening × List AddressedOpening =>
        kilianBindingOutput V p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd enc encBits) (encProd (encList encAddressed) (encList encAddressed)))
      encMerkleBindingOutput := by
  have _ := PCPVerifier.isPolyTime_queryTable hV hcoins
  realize_ppt [kilianBindingOutput, kilianConflict, kilianPosition]

/-- **The reduction is efficient**: the binding adversary of a strict PPT cheating prover is strict
PPT, for a polynomial-time PCP verifier with `O(log n)` random bits. -/
theorem isPPT_kilianBindingAdversary (hV : V.PolyTime enc)
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) {P : KilianProver α}
    (hP : P.IsPPT enc) : IsPPT encMerkleBindingOutput (kilianBindingAdversary V P) := by
  have _ := hP.commit.on
  have _ := hP.answer
  have _ := isPPTOn_kilianChallenges hV
  have _ := computableInPolyTime_kilianOpenings hV
  have _ := computableInPolyTime_kilianBindingOutput hV hcoins
  rw [IsPPT]
  realize_ppt [kilianBindingAdversary]

end Efficiency

/-! ### Computational soundness -/

/-- The exact soundness bound composed with the reduction of
`CollisionResistantOn.merklePositionBinding`, for a hash whose digests have the length of the key:
`Pr[x ∉ L ∧ accept] ≤ 2⁻ⁿ + M · √Adv^CR(merkleCollisionFinder H (kilianBindingAdversary P), n)`. -/
theorem succProbability_kilianSoundnessGame_le_collision (hlen : ∀ k y, (H k y).length = k.length)
    (L : Set α) (P : KilianProver α) (n M : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    (hM : ∀ k : List Bool, k.length = n → ∀ c ∈ (ProbComp.eval (P.commit n k)).support,
      (V.queryTable c.stmt).length ≤ M) :
    Game.succProbability (ProbComp.eval (kilianSoundnessGame H V L P n)) ≤
      (1 / 2) ^ n + M * NNReal.sqrt (Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true) (merkleCollisionFinder H (kilianBindingAdversary V P))
          n))) := by
  have hall := succProbability_collisionGame_le_of_extract (H₁ := H) (H₂ := H)
    (valid₁ := merkleHashDomain fun _ leaf => leaf.length == 1) (valid₂ := fun _ _ => true)
    (fun _ _ m₁ m₂ => (m₁, m₂))
    (merkleCollisionFinder H (kilianBindingAdversary V P)) n fun _ _ _ _ hcol => by
      rw [isCollision_eq_true_iff] at hcol ⊢
      exact ⟨rfl, rfl, hcol.2.2⟩
  simp only [Prod.mk.eta, bind_pure] at hall
  exact (succProbability_kilianSoundnessGame_le L P n M hsound hM).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (NNReal.sqrt_le_sqrt.mpr
      ((succProbability_merkleBindingGame_le hlen _ n).trans hall)) (by positivity)))

/-- **Kilian's protocol is computationally sound** ([BarakGoldreich2001], Construction 3.4 and
Lemma 3.5, for uniform adversaries and compact tables): for a polynomial-time PCP verifier for `L`
with `O(log n)` random bits and any number of queries, and a collision-resistant `HashFamily`,
every uniform strict PPT cheating prover convinces the verifier of a statement outside `L` with
negligible probability. -/
theorem HashFamily.kilianSound (hH : HashFamily H) {enc : α ↪ List Bool} {L : Set α} {c : ℕ}
    {q : ℕ → ℕ} (hV : V.PolyTime enc)
    (hpcp : IsPCPVerifier enc (fun m => c * (Nat.log 2 m + 1)) q V L) :
    KilianSound H V enc L := by
  intro P hP
  have hcoins := hpcp.coins_le
  obtain ⟨c₁, d₁, hlen₁⟩ := hP.commit.on.length_le
  have hq : ComputableInPolyTime (fun c : KilianCommitment α => V.queryTable c.stmt)
      (encKilianCommitment enc) (encList encNat) :=
    (PCPVerifier.isPolyTime_queryTable hV hcoins).comp (by fun_prop)
  obtain ⟨c₂, d₂, hlen₂⟩ := hq.polyBounded_length.exists_le
  have hM (n : ℕ) (k : List Bool) (hk : k.length = n) (cm : KilianCommitment α)
      (hout : cm ∈ (ProbComp.eval (P.commit n k)).support) :
      (V.queryTable cm.stmt).length ≤ c₂ * (c₁ * (3 * n + 2) ^ d₁ + 1) ^ d₂ := by
    have h₁ := hlen₁ (n, k) _ hout
    have hin : (encProd encUnary encBits (n, k)).length + 1 = 3 * n + 2 := by
      simp [hk]
      ring
    rw [hin] at h₁
    calc (V.queryTable cm.stmt).length ≤ (encList encNat (V.queryTable cm.stmt)).length :=
          length_le_length_encList _ _
      _ ≤ c₂ * ((encKilianCommitment enc cm).length + 1) ^ d₂ := hlen₂ cm
      _ ≤ c₂ * (c₁ * (3 * n + 2) ^ d₁ + 1) ^ d₂ := by gcongr
  have hbind := (merklePositionBinding_of_hashFamily hH fun _ leaf => leaf.length == 1).negligible _
    (isPPT_kilianBindingAdversary hV hcoins hP)
  negligible using fun n => succProbability_kilianSoundnessGame_le L P n _ hpcp.sound (hM n)

/-- **Verifier input size against strict PPT provers**: for a PCP verifier using
`O(log |enc x|)` random bits and any uniform strict PPT cheating prover `P`, every verifier view
supported in `kilianSoundnessGame` at security parameter `n` has encoded length bounded by a
polynomially bounded function of `n`. -/
theorem length_kilianVerifierInput_of_isPPT_le {enc : α ↪ List Bool} {c : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    {P : KilianProver α} (hP : P.IsPPT enc) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      ∀ (n : ℕ) (k : List Bool), k.length = n →
        ∀ cm ∈ (ProbComp.eval (P.commit n k)).support,
          ∀ ρs ∈ (ProbComp.eval (kilianChallenges V n cm.stmt)).support,
            ∀ resp ∈ (ProbComp.eval (P.answer n cm.state ρs)).support,
              (encKilianView enc
                { key := k, stmt := cm.stmt, root := cm.root,
                  challenges := ρs, response := resp }).length ≤ p n := by
  obtain ⟨c₁, d₁, hlen₁⟩ := hP.commit.on.length_le
  obtain ⟨c₂, d₂, hlen₂⟩ := hP.answer.length_le
  let B₁ : ℕ → ℕ := fun n => c₁ * (3 * n + 2) ^ d₁
  let B₂ : ℕ → ℕ := fun n =>
    2 * (2 * n + 1) + 1 + (2 * B₁ n + 1 + n * (2 * (c * (B₁ n + 1)) + 1)) + 1
  let Bresp : ℕ → ℕ := fun n => c₂ * (B₂ n) ^ d₂
  let pBound : ℕ → ℕ := fun n =>
    2 * (2 * (2 * (2 * n + 1) + 1 + (2 * B₁ n + 1 + B₁ n)) + 1) + 1 +
      (2 * (n * (2 * (c * (B₁ n + 1)) + 1)) + 1 + Bresp n)
  refine ⟨pBound, ?_, fun n k hk cm hcm_mem ρs hρs_mem resp hresp_mem => ?_⟩
  · dsimp only [pBound, Bresp, B₂, B₁]
    fun_prop
  · have hcm : (encKilianCommitment enc cm).length ≤ B₁ n := by
      have h₁ := hlen₁ (n, k) cm hcm_mem
      have hin : (encProd encUnary encBits (n, k)).length + 1 = 3 * n + 2 := by
        simp [hk]
        ring
      rwa [hin] at h₁
    obtain ⟨hx, hroot, hstate⟩ :
        (enc cm.stmt).length ≤ B₁ n ∧ cm.root.length ≤ B₁ n ∧ cm.state.length ≤ B₁ n := by
      enc_len [encKilianCommitment_apply, encKilianMessage_apply] at hcm
    rw [kilianChallenges, ProbComp.mem_support_replicate_iff] at hρs_mem
    have hchal_elem : ∀ ρ ∈ ρs, ρ.length ≤ c * (B₁ n + 1) := by
      intro ρ hρ
      have hlen_eq : ρ.length = V.coins cm.stmt :=
        BitString.length_of_mem_support_uniformList (by simpa using hρs_mem.2 ρ hρ)
      rw [hlen_eq]
      exact (hcoins cm.stmt).trans
        (Nat.mul_le_mul_left c (Nat.succ_le_succ ((Nat.log_le_self 2 _).trans hx)))
    have hchallenges : (encList encBits ρs).length ≤ n * (2 * (c * (B₁ n + 1)) + 1) :=
      (length_encList_le encBits ρs hchal_elem).trans (by rw [hρs_mem.1])
    have hresp : (encKilianResponse resp).length ≤ Bresp n := by
      have ha := hlen₂ (n, cm.state, ρs) resp hresp_mem
      refine ha.trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left ?_ d₂))
      enc_len [B₂]
    enc_len [encKilianView_apply, encKilianClaim_apply, hk, pBound]

private theorem exists_monotone_polyBound {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ g : ℕ → ℕ, PolynomiallyBounded g ∧ Monotone g ∧ ∀ m, f m ≤ g m := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hf
  exact ⟨fun m => c * (m + 1) ^ d, polynomiallyBounded_iff_le.mpr ⟨c, d, fun _ => le_rfl⟩,
    fun _ _ hab => Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hab) d), hle⟩

/-- **Machine-level verifier runtime and space against strict PPT provers**: under a
polynomial-time hash with `n`-bit digests and a polynomial-time PCP verifier using `O(log |enc x|)`
random bits, there is one fixed binary multi-tape Turing machine (independent of the prover `P`)
computing `kilianVerify` on every `KilianView α` in polynomial time and space in the
encoded view, whose time and space on every transcript supported in `kilianSoundnessGame` against
any uniform strict PPT prover `P` are bounded by polynomially bounded functions of `n`. -/
theorem computableInTimeAndSpace_kilianVerify_of_isPPT {enc : α ↪ List Bool} {c : ℕ}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length) (hV : V.PolyTime enc)
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State)
      (t s : ℕ → ℕ),
      PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      tm.ComputesFunInTimeAndSpace (encKilianView enc) encBool
        (fun v => kilianVerify H V v.key v.stmt v.root v.challenges v.response)
        (fun v => t (encKilianView enc v).length)
        (fun v => s (encKilianView enc v).length) ∧
      ∀ (P : KilianProver α), P.IsPPT enc →
        ∃ tAdv sAdv : ℕ → ℕ,
          PolynomiallyBounded tAdv ∧ PolynomiallyBounded sAdv ∧
          ∀ (n : ℕ) (key : List Bool), key.length = n →
            ∀ cm ∈ (ProbComp.eval (P.commit n key)).support,
              ∀ ρs ∈ (ProbComp.eval (kilianChallenges V n cm.stmt)).support,
                ∀ resp ∈ (ProbComp.eval (P.answer n cm.state ρs)).support,
                  let view : KilianView α :=
                    { key := key, stmt := cm.stmt, root := cm.root,
                      challenges := ρs, response := resp }
                  t (encKilianView enc view).length ≤ tAdv n ∧
                  s (encKilianView enc view).length ≤ sAdv n ∧
                  tm.ComputesInTimeAndSpace (encKilianView enc view)
                    (encBool (kilianVerify H V key cm.stmt cm.root ρs resp))
                    (tAdv n) (sAdv n) := by
  obtain ⟨t₀, s₀, ht₀, hs₀, kTM, State, hfin, tm, htm⟩ :=
    computableInPolyTime_kilianVerify hH hlen hV hcoins
  obtain ⟨t, ht_pb, ht_mono, htle⟩ := exists_monotone_polyBound ht₀
  obtain ⟨s, hs_pb, hs_mono, hsle⟩ := exists_monotone_polyBound hs₀
  have htm' := htm.mono (fun v => htle _) (fun v => hsle _)
  refine ⟨kTM, State, hfin, tm, t, s, ht_pb, hs_pb, htm', fun P hP => ?_⟩
  obtain ⟨pBound, hpBound, hlen_view⟩ := length_kilianVerifierInput_of_isPPT_le hcoins hP
  refine ⟨fun n => t (pBound n), fun n => s (pBound n), ht_pb.comp hpBound, hs_pb.comp hpBound,
    fun n key hk cm hcm ρs hρs resp hresp => ?_⟩
  let view : KilianView α :=
    { key := key, stmt := cm.stmt, root := cm.root, challenges := ρs, response := resp }
  have hlenV := hlen_view n key hk cm hcm ρs hρs resp hresp
  exact ⟨ht_mono hlenV, hs_mono hlenV,
    ⟨(htm' view).1, (htm' view).2.1.mono (ht_mono hlenV),
      (htm' view).2.2.mono (hs_mono hlenV)⟩⟩

end Cslib.Crypto
