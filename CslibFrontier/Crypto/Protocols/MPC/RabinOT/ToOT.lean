/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential
public import CslibFrontier.Crypto.Protocols.MPC.RabinOT

import CslibFrontier.Probability.Concentration
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Probability.PMF.Marginal

/-!
# 1-out-of-2 Oblivious Transfer from Rabin Oblivious Transfer

**Standalone concrete reduction** (relates to #1212; motivated by [Crepeau1988] and [Rabin1981],
not claiming a primary-source-checked theorem locator from either paper): realizes 1-out-of-2 bit
oblivious transfer (`otWorld Bool ()`) from `3 * k` sequential invocations of `rabinOTSpec`, with
statistical semi-honest security against every static coalition `I : Finset (Fin 2)` and every
(computationally unbounded) distinguisher, using unrestricted `ProbComp` simulators (no `IsPPTOn`
witness):

1. **Sequential Rabin transfers:** `3 * k` sequential Rabin transfers whose erasure coins are
   independent and uniform (private helpers matching the pattern of `BatchOT.Sequential`).
2. **Protocol** (`crepeauOTProtocol`): the sender `(m₀, m₁)` feeds `3 * k` uniform bits `xs` to
   the Rabin transfers; the receiver with choice bit `c` and uniform permutation `π` picks
   `(I₀, I₁)` so that on the good event (at least `k` received and at least `k` erased transfers),
   `I_c` has `k` received indices and `I_{!c}` has `k` erased ones; the sender replies
   `z_b = m_b ⊕ ⨁_{j ∈ I_b} xs j` and the receiver unmasks `z_c`.
3. **Security** (`semiHonestAdvantage_crepeauOT_le`, `crepeauOT_receiverPrivacy_exact`,
   `crepeauOT_output_error_le`): statistical semi-honest advantage at most `2 * exp (-k / 6)` for
   all `k : ℕ` (trivial at `k = 0` since advantage `≤ 1 ≤ 2`; via Hoeffding [Hoeffding1963] and
   `PRHL.approxCoupled_bind_up_to_bad` couplings for `0 < k`), exact zero-error receiver choice-bit
   privacy against a corrupted sender, and statistical output error at most `2 * exp (-k / 6)`.

The reverse direction (`otWorld` to `rabinOTFunctionality`) is in
`CslibFrontier.Crypto.Protocols.MPC.RabinOT.FromOT`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CrepeauCoins`, `Cslib.Crypto.Protocols.MPC.crepeauOTSchedule`,
  `Cslib.Crypto.Protocols.MPC.crepeauOTProtocol`, `Cslib.Crypto.Protocols.MPC.crepeauOTSim`

## Main results

* `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_crepeauOT_le`
* `Cslib.Crypto.Protocols.MPC.crepeauOT_receiverPrivacy_exact`
* `Cslib.Crypto.Protocols.MPC.crepeauOT_output_error_le`
* `Cslib.Crypto.Protocols.MPC.oracleRounds_crepeauOTSchedule`

## References

* [C. Crépeau, *Equivalence Between Two Flavours of Oblivious Transfers*][Crepeau1988].
* [M. O. Rabin, *How to Exchange Secrets with Oblivious Transfer*][Rabin1981].
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963].
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability

/-! ### Sequential Rabin oblivious transfer rounds -/

/-- The schedule of `n` sequential Rabin oblivious transfers, with the sender in slot `0` and the
receiver in slot `1` of every transfer. -/
private abbrev rabinSeqSchedule (n : ℕ) : Schedule 2 rabinOTSpec :=
  List.replicate n (.oracle () (Function.Embedding.refl (Fin 2)))

/-- `n` sequential Rabin transfers from the states `State`: in round `j` party `s` submits
`query j s` of its initial state, and at the end party `s` outputs `output s` of its initial state
and of its `n` answers, in the order of the rounds. -/
private def seqRabinSteps {Out : Fin 2 → Type} : (n : ℕ) → {State : Fin 2 → Type} →
    (Fin n → (s : Fin 2) → State s → rabinOTSpec.Query () s) →
    ((s : Fin 2) → State s → (Fin n → rabinOTSpec.Answer () s) → Out s) →
    Steps State Out (rabinSeqSchedule n)
  | 0, _, _, output => .done fun s st => output s st Fin.elim0
  | n + 1, _, query, output =>
    Steps.oracle (spec := rabinOTSpec) (op := ()) (parties := Function.Embedding.refl (Fin 2))
      (fun s st => query 0 s st)
      (seqRabinSteps n (fun j s st => query j.succ s st.1)
        fun s st ans => output s st.1 (Fin.cons (st.2 s rfl) ans))

/-- The transcript that party `i` receives along `rabinSeqSchedule n` when its answer in round
`j` is `ans j`. -/
private def seqRabinReceived : (n : ℕ) → (i : Fin 2) → (Fin n → rabinOTSpec.Answer () i) →
    (rabinSeqSchedule n).Received i
  | 0, _, _ => ()
  | n + 1, i, ans =>
    (fun s hs => (show s = i from hs) ▸ ans 0, seqRabinReceived n i fun j => ans j.succ)

private theorem evalWith_seqRabinSteps {Out : Fin 2 → Type} (n : ℕ) {State : Fin 2 → Type}
    (query : Fin n → (s : Fin 2) → State s → rabinOTSpec.Query () s)
    (output : (s : Fin 2) → State s → (Fin n → rabinOTSpec.Answer () s) → Out s)
    (st : (i : Fin 2) → State i) :
    (seqRabinSteps n query output).evalWith rabinOTWorld st =
      (PMF.uniformOfFintype (Fin n → Bool)).map fun u i =>
        seqRabinReceived n i fun j => rabinOTAnswer (fun s => query j s (st s)) (u j) i := by
  induction n generalizing State with
  | zero =>
    rw [seqRabinSteps, Steps.evalWith_done]
    exact (PMF.map_const _ _).symm
  | succ n ih =>
    rw [seqRabinSteps, Steps.evalWith_oracle, eval_rabinOTWorld, PMF.bind_map]
    simp only [Function.comp_def, ih, PMF.map_comp]
    rw [show PMF.uniformOfFintype (Fin (n + 1) → Bool) =
        (PMF.uniformOfFintype Bool).bind fun b =>
          (PMF.uniformOfFintype (Fin n → Bool)).map (Fin.cons b) by
        rw [← PMF.pi_uniformOfFintype, PMF.pi_fin_succ, PMF.pi_uniformOfFintype],
      PMF.map_bind]
    congr 1
    funext b
    symm
    apply PMF.map_map_eq_map
    exact fun _ => funext fun _ => Prod.ext (funext fun _ => funext fun | rfl => rfl) rfl

private theorem outputAt_seqRabinSteps {Out : Fin 2 → Type} (n : ℕ) {State : Fin 2 → Type}
    (query : Fin n → (s : Fin 2) → State s → rabinOTSpec.Query () s)
    (output : (s : Fin 2) → State s → (Fin n → rabinOTSpec.Answer () s) → Out s)
    (i : Fin 2) (st : State i) (ans : Fin n → rabinOTSpec.Answer () i) :
    (seqRabinSteps n query output).outputAt i st (seqRabinReceived n i ans) =
      output i st ans := by
  induction n generalizing State with
  | zero => exact congrArg (output i st) (funext fun j => j.elim0)
  | succ n ih =>
    rw [seqRabinSteps, seqRabinReceived, Steps.outputAt, ih]
    exact congrArg (output i st) (Fin.cons_self_tail ans)

/-! ### Protocol definition -/

/-- Private randomness of `crepeauOTProtocol k`: the sender (party `0`) draws `3 * k` uniform bits
and the receiver (party `1`) draws a uniform permutation of `Fin (3 * k)`. -/
abbrev CrepeauCoins (k : ℕ) : Fin 2 → Type :=
  Fin.cases (Fin (3 * k) → Bool) (fun _ => Equiv.Perm (Fin (3 * k)))

/-- Package the sender's bits `xs` and the receiver's permutation `π` into a coin tuple. -/
private def crepeauCoins {k : ℕ} (xs : Fin (3 * k) → Bool) (π : Equiv.Perm (Fin (3 * k)))
    (i : Fin 2) : CrepeauCoins k i :=
  Fin.cases (motive := CrepeauCoins k) xs (fun _ => π) i

/-- Independent local coin samplers of `crepeauOTProtocol k`. -/
private noncomputable def crepeauSampleCoins (k : ℕ) (i : Fin 2) : ProbComp (CrepeauCoins k i) :=
  Fin.cases (motive := fun i => ProbComp (CrepeauCoins k i))
    (ProbComp.uniform (Fin (3 * k) → Bool))
    (fun _ => ProbComp.uniform (Equiv.Perm (Fin (3 * k)))) i

/-- The first `k` elements of `s` in the natural order of `Fin n`. -/
private def crepeauFirst {n : ℕ} (k : ℕ) (s : Finset (Fin n)) : Finset (Fin n) :=
  s.filter fun j => (s.filter (· < j)).card < k

/-- The set of received (non-erased) transfer indices for the erasure pattern `u`. -/
private def crepeauReceivedSet {n : ℕ} (u : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j => u j = true

/-- The set of erased transfer indices for the erasure pattern `u`. -/
private def crepeauErasedSet {n : ℕ} (u : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j => u j = false

/-- The good event of `crepeauOTProtocol k`: at least `k` received and at least `k` erased
transfers among the `3 * k` Rabin calls. -/
private def CrepeauGood (k : ℕ) (u : Fin (3 * k) → Bool) : Prop :=
  k ≤ (crepeauReceivedSet u).card ∧ k ≤ (crepeauErasedSet u).card

private instance (k : ℕ) (u : Fin (3 * k) → Bool) : Decidable (CrepeauGood k u) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The receiver's pair `(A, B)` of index subsets before ordering by choice bit: on `CrepeauGood`,
the first `k` received and first `k` erased indices in the order of `π`; otherwise the fallback
blocks `{π j | j < k}` and `{π j | k ≤ j < 2 * k}`. -/
private def crepeauPair (k : ℕ) (u : Fin (3 * k) → Bool) (π : Equiv.Perm (Fin (3 * k))) :
    Finset (Fin (3 * k)) × Finset (Fin (3 * k)) :=
  if CrepeauGood k u then
    ((crepeauFirst k (crepeauReceivedSet (u ∘ π))).map π.toEmbedding,
      (crepeauFirst k (crepeauErasedSet (u ∘ π))).map π.toEmbedding)
  else
    ((Finset.univ.filter fun j : Fin (3 * k) => j.val < k).map π.toEmbedding,
      (Finset.univ.filter fun j : Fin (3 * k) => k ≤ j.val ∧ j.val < 2 * k).map π.toEmbedding)

/-- Receiver subset selection: `(A, B)` if `c = false` and `(B, A)` if `c = true`, where
`(A, B) = crepeauPair k u π`. -/
private def crepeauSelectSubsets (k : ℕ) (c : Bool) (u : Fin (3 * k) → Bool)
    (π : Equiv.Perm (Fin (3 * k))) : Finset (Fin (3 * k)) × Finset (Fin (3 * k)) :=
  if c then ((crepeauPair k u π).2, (crepeauPair k u π).1) else crepeauPair k u π

/-- The sender's masked messages `(m₀ + ⊕_{j ∈ I₀} xs j, m₁ + ⊕_{j ∈ I₁} xs j)`, where `+` is
`Bool` XOR. -/
private def crepeauMask {n : ℕ} (m : Bool × Bool) (xs : Fin n → Bool)
    (I : Finset (Fin n) × Finset (Fin n)) : Bool × Bool :=
  (m.1 + ∑ j ∈ I.1, xs j, m.2 + ∑ j ∈ I.2, xs j)

/-- The receiver's output: unmask `z_c` with the received bits on `I_c` (erasures as `false`). -/
private def crepeauReceiverOutput (k : ℕ) (c : Bool) (π : Equiv.Perm (Fin (3 * k)))
    (ans : Fin (3 * k) → Option Bool) (z : Bool × Bool) : Bool :=
  let I := crepeauSelectSubsets k c (fun j => (ans j).isSome) π
  (if c then z.2 else z.1) + ∑ j ∈ (if c then I.2 else I.1), (ans j).getD false

/-- The schedule of `crepeauOTProtocol k`: `3 * k` sequential Rabin transfers followed by
`(I₀, I₁)` from receiver to sender and `(z₀, z₁)` from sender to receiver. -/
@[expose, reducible] def crepeauOTSchedule (k : ℕ) : Schedule 2 rabinOTSpec :=
  List.replicate (3 * k) (.oracle () (Function.Embedding.refl (Fin 2))) ++
    [.message 1 0 (Finset (Fin (3 * k)) × Finset (Fin (3 * k))), .message 0 1 (Bool × Bool)]

/-- Party state after the `3 * k` Rabin transfers: input, coins, and `3 * k` answers. -/
private abbrev CrepeauMid (k : ℕ) (s : Fin 2) : Type :=
  ((otSpec Bool).Query () s × CrepeauCoins k s) × (Fin (3 * k) → rabinOTSpec.Answer () s)

/-- Query of party `s` in Rabin transfer `j`: the sender submits `xs j`; receiver submits `()`. -/
private def crepeauQuery {k : ℕ} (j : Fin (3 * k)) (s : Fin 2) :
    (otSpec Bool).Query () s × CrepeauCoins k s → rabinOTSpec.Query () s :=
  Fin.cases (motive := fun s => (otSpec Bool).Query () s × CrepeauCoins k s →
      rabinOTSpec.Query () s)
    (fun (_, xs) => xs j) (fun _ _ => ()) s

/-- Final output extraction of `crepeauOTProtocol k`. -/
private def crepeauOutput (k : ℕ) (s : Fin 2) :
    ((CrepeauMid k s ×
      (Round.message (spec := rabinOTSpec) 1 0
        (Finset (Fin (3 * k)) × Finset (Fin (3 * k)))).Received s) ×
      (Round.message (spec := rabinOTSpec) 0 1 (Bool × Bool)).Received s) →
      (otSpec Bool).Answer () s :=
  Fin.cases (motive := fun s => ((CrepeauMid k s ×
      (Round.message (spec := rabinOTSpec) 1 0
        (Finset (Fin (3 * k)) × Finset (Fin (3 * k)))).Received s) ×
      (Round.message (spec := rabinOTSpec) 0 1 (Bool × Bool)).Received s) →
      (otSpec Bool).Answer () s)
    (fun _ => ())
    (fun j ((((c, π), ans), _), z) =>
      crepeauReceiverOutput k c π ans (z (by rw [Subsingleton.elim j 0]; rfl))) s

/-- The two message rounds of `crepeauOTProtocol k` after the Rabin transfers. -/
private def crepeauTail (k : ℕ) :
    Steps (spec := rabinOTSpec) (CrepeauMid k) ((otSpec Bool).Answer ())
      [.message 1 0 (Finset (Fin (3 * k)) × Finset (Fin (3 * k))), .message 0 1 (Bool × Bool)] :=
  Steps.message (sender := 1) (receiver := 0)
    (fun ((c, π), ans) => crepeauSelectSubsets k c (fun j => (ans j).isSome) π)
    (Steps.message (sender := 0) (receiver := 1)
      (fun (((m, xs), _), sets) => crepeauMask m xs (sets rfl))
      (Steps.done (crepeauOutput k)))

/-- Reduction realizing 1-out-of-2 bit oblivious transfer from `3 * k` sequential Rabin oblivious
transfers of uniform sender bits, one receiver message `(I₀, I₁)`, and one sender message
`(z₀, z₁)`. -/
noncomputable def crepeauOTProtocol (k : ℕ) :
    Protocol 2 rabinOTSpec (crepeauOTSchedule k) ((otSpec Bool).Query ()) (CrepeauCoins k)
      ((otSpec Bool).Answer ()) where
  sampleCoins := crepeauSampleCoins k
  steps := (seqRabinSteps (3 * k) crepeauQuery (fun _ st ans => (st, ans))).append (crepeauTail k)

/-! ### Exact execution characterization -/

/-- Joint randomness of `crepeauOTProtocol k`: sender bits `xs`, receiver permutation `π`, and
the `3 * k` Rabin erasure coins `u`. -/
private abbrev CrepeauOmega (k : ℕ) : Type :=
  (Fin (3 * k) → Bool) × Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool)

/-- The answer of Rabin transfer `j` to party `i` on inputs `x` and randomness `(xs, π, u)`. -/
private def crepeauRealAns (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    CrepeauOmega k → (i : Fin 2) → Fin (3 * k) → rabinOTSpec.Answer () i
  | (xs, π, u), i, j =>
    rabinOTAnswer (fun s => crepeauQuery j s (x s, crepeauCoins xs π s)) (u j) i

/-- The receiver's subsets `(I₀, I₁)` on inputs `x` and randomness `(xs, π, u)`. -/
private def crepeauSets (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    CrepeauOmega k → Finset (Fin (3 * k)) × Finset (Fin (3 * k))
  | (_, π, u) => crepeauSelectSubsets k (x 1) u π

/-- The sender's masked messages `(z₀, z₁)` on inputs `x` and randomness `ω`. -/
private def crepeauZ (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    CrepeauOmega k → Bool × Bool
  | ω@(xs, _, _) => crepeauMask (x 0) xs (crepeauSets k x ω)

/-- The transcript received by party `i` on inputs `x` and randomness `ω`. -/
private def crepeauReceived (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i)
    (ω : CrepeauOmega k) (i : Fin 2) : (crepeauOTSchedule k).Received i :=
  Schedule.Received.append (seqRabinReceived (3 * k) i (crepeauRealAns k x ω i))
    (Round.deliverMessage (crepeauSets k x ω) i, Round.deliverMessage (crepeauZ k x ω) i, ())

/-- The view of party `i` on inputs `x` and randomness `ω`. -/
private def crepeauView (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    CrepeauOmega k → (i : Fin 2) →
      PartyView ((otSpec Bool).Query ()) (CrepeauCoins k) (crepeauOTSchedule k) i
  | ω@(xs, π, _), i => ⟨x i, crepeauCoins xs π i, crepeauReceived k x ω i⟩

/-- The outputs of both parties on inputs `x` and randomness `ω`. -/
private def crepeauOutputs (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    CrepeauOmega k → (i : Fin 2) → (otSpec Bool).Answer () i
  | ω@(_, π, _), i =>
    Fin.cases (motive := fun i => (otSpec Bool).Answer () i) ()
      (fun _ => crepeauReceiverOutput k (x 1) π (crepeauRealAns k x ω 1) (crepeauZ k x ω)) i

private theorem isSome_crepeauRealAns (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i)
    (xs : Fin (3 * k) → Bool) (π : Equiv.Perm (Fin (3 * k))) (u : Fin (3 * k) → Bool) :
    (fun j => (crepeauRealAns k x (xs, π, u) 1 j).isSome) = u := by
  funext j
  simp only [crepeauRealAns, rabinOTAnswer_one]
  cases u j <;> rfl

private theorem eval_pi_crepeauSampleCoins (k : ℕ) :
    ProbComp.eval (OracleComp.pi (crepeauSampleCoins k)) =
      (PMF.uniformOfFintype (Fin (3 * k) → Bool)).bind fun xs =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin (3 * k)))).map (crepeauCoins xs) := by
  rw [OracleComp.pi_succ, ProbComp.eval_bind]
  refine congr (congrArg PMF.bind (ProbComp.eval_uniform (Fin (3 * k) → Bool)))
    (funext fun xs => ?_)
  have h1 : ProbComp.eval (OracleComp.pi fun i : Fin 1 => crepeauSampleCoins k i.succ) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin (3 * k)))).map
        (fun π : Equiv.Perm (Fin (3 * k)) =>
          Fin.cons (α := fun j : Fin 1 => CrepeauCoins k j.succ) π fun i => i.elim0) := by
    rw [OracleComp.pi_succ, ProbComp.eval_bind, OracleComp.pi_zero, PMF.map]
    refine congr (congrArg PMF.bind (ProbComp.eval_uniform (Equiv.Perm (Fin (3 * k)))))
      (funext fun π => ?_)
    simp only [pmf_norm, Function.comp_def]
  rw [ProbComp.eval_map, h1, PMF.map_comp]
  exact congrArg (fun f => PMF.map f _) (funext fun π =>
    funext (β := CrepeauCoins k) fun i => by fin_cases i <;> rfl)

private theorem evalWith_crepeauOTProtocol_steps (k : ℕ)
    (x : (i : Fin 2) → (otSpec Bool).Query () i)
    (xs : Fin (3 * k) → Bool) (π : Equiv.Perm (Fin (3 * k))) :
    (crepeauOTProtocol k).steps.evalWith rabinOTWorld (fun i => (x i, crepeauCoins xs π i)) =
      (PMF.uniformOfFintype (Fin (3 * k) → Bool)).map fun u =>
        crepeauReceived k x (xs, π, u) := by
  simp only [crepeauOTProtocol]
  rw [Steps.evalWith_append, evalWith_seqRabinSteps, PMF.bind_map]
  simp only [Function.comp_def, outputAt_seqRabinSteps, crepeauTail, Steps.evalWith_message,
    Steps.evalWith_done, PMF.pure_map]
  refine congrArg _ (funext fun u => ?_)
  have h : (fun j => (rabinOTAnswer (fun s => crepeauQuery j s (x s, crepeauCoins xs π s))
      (u j) 1).isSome) = u := isSome_crepeauRealAns k x xs π u
  rw [h]
  rfl

/-- Exact execution of `crepeauOTProtocol k` in `rabinOTWorld`: views and outputs are the
deterministic functions `crepeauView` and `crepeauOutputs` of the uniform joint randomness
`ω = (xs, π, u)`. -/
private theorem evalWith_crepeauOTProtocol (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    (crepeauOTProtocol k).evalWith rabinOTWorld x =
      (PMF.uniformOfFintype (CrepeauOmega k)).map fun ω =>
        (crepeauView k x ω, crepeauOutputs k x ω) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (crepeauSampleCoins k))).bind _ = _
  rw [eval_pi_crepeauSampleCoins, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, evalWith_crepeauOTProtocol_steps, PMF.map_comp]
  simp only [PMF.uniformOfFintype_bind_map]
  refine congrArg (fun F => PMF.map F _) (funext fun ω => Prod.ext rfl (funext fun i => ?_))
  simp only [Protocol.outputOfView, crepeauOTProtocol, crepeauReceived, Steps.outputAt_append,
    outputAt_seqRabinSteps]
  fin_cases i <;> rfl

/-! ### Simulators -/

/-- Replayed input tuple built solely from coalition inputs `xI` and ideal outputs `yI`. -/
private def crepeauSimInput (I : Finset (Fin 2)) (xI : (i : I) → (otSpec Bool).Query () i)
    (yI : (i : I) → (otSpec Bool).Answer () i) : (i : Fin 2) → (otSpec Bool).Query () i :=
  Fin.cases (motive := fun i => (otSpec Bool).Query () i)
    (if h0 : (0 : Fin 2) ∈ I then xI ⟨0, h0⟩
      else if h1 : (1 : Fin 2) ∈ I then
        (if (show Bool from xI ⟨1, h1⟩) = true then (false, (show Bool from yI ⟨1, h1⟩))
          else ((show Bool from yI ⟨1, h1⟩), false))
      else (false, false))
    (fun _ => if h1 : (1 : Fin 2) ∈ I then (show Bool from xI ⟨1, h1⟩) else false)

/-- Semi-honest coalition simulator for `crepeauOTProtocol k`: samples uniform `ω : CrepeauOmega k`
and returns the coalition's views of an honest execution on `crepeauSimInput I xI yI`. -/
noncomputable def crepeauOTSim (k : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (crepeauOTSchedule k) ((otSpec Bool).Query ()) (CrepeauCoins k)
      ((otSpec Bool).Answer ()) I :=
  fun xI yI => do
    let ω ← ProbComp.uniform (CrepeauOmega k)
    return fun i => crepeauView k (crepeauSimInput I xI yI) ω i.val

/-! ### The bad event and its Hoeffding bound -/

private theorem crepeau_badEvent_le (k : ℕ) :
    ((PMF.uniformOfFintype (Fin (3 * k) → Bool)).toOuterMeasure
      {u | (Finset.univ.filter fun j => u j = true).card < k ∨
        2 * k ≤ (Finset.univ.filter fun j => u j = true).card}).toReal ≤
      2 * Real.exp (-(k : ℝ) / 6) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    linarith [PMF.toOuterMeasure_toReal_le_one (PMF.uniformOfFintype (Fin (3 * 0) → Bool))
      {u | (Finset.univ.filter fun j => u j = true).card < 0 ∨
        2 * 0 ≤ (Finset.univ.filter fun j => u j = true).card}]
  rw [← PMF.pi_uniformOfFintype]
  have h := Cslib.Probability.PMF.iid_bool_count_far_le (N := 3 * k) (by omega)
    (PMF.uniformOfFintype Bool) (ε := (k : ℝ) / 2) (by positivity)
  have hexp : -2 * ((k : ℝ) / 2) ^ 2 / (3 * k : ℕ) = -(k : ℝ) / 6 := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    push_cast; field_simp; ring
  rw [hexp] at h
  refine le_trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ fun u hu => ?_)) h
  simp only [Set.mem_ofPred_eq, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Nat.cast_mul] at hu ⊢
  rcases hu with hu | hu
  · rw [abs_sub_comm]; exact le_abs.mpr (Or.inl (by cast_linarith [hu]))
  · exact le_abs.mpr (Or.inl (by cast_linarith [hu]))

/-! ### Combinatorics of the subset selection -/

private theorem min'_mem_crepeauFirst {n k : ℕ} (hk : 0 < k) (s : Finset (Fin n))
    (hs : s.Nonempty) : s.min' hs ∈ crepeauFirst k s := by
  refine Finset.mem_filter.mpr ⟨s.min'_mem hs, ?_⟩
  rw [Finset.card_eq_zero.mpr]
  · exact hk
  · exact Finset.filter_eq_empty_iff.mpr fun j hj => not_lt.mpr (s.min'_le j hj)

private theorem crepeauReceivedSet_not {n : ℕ} (u : Fin n → Bool) :
    crepeauReceivedSet (fun j => !u j) = crepeauErasedSet u := by
  ext j
  simp [crepeauReceivedSet, crepeauErasedSet]

private theorem crepeauErasedSet_not {n : ℕ} (u : Fin n → Bool) :
    crepeauErasedSet (fun j => !u j) = crepeauReceivedSet u := by
  ext j
  simp [crepeauReceivedSet, crepeauErasedSet]

private theorem crepeauGood_not_iff {k : ℕ} (u : Fin (3 * k) → Bool) :
    CrepeauGood k (fun j => !u j) ↔ CrepeauGood k u := by
  simp only [CrepeauGood, crepeauReceivedSet_not, crepeauErasedSet_not]
  exact and_comm

private theorem crepeauPair_fst_subset {k : ℕ} {u : Fin (3 * k) → Bool} (hu : CrepeauGood k u)
    (π : Equiv.Perm (Fin (3 * k))) : (crepeauPair k u π).1 ⊆ crepeauReceivedSet u := by
  intro j hj
  simp only [crepeauPair, hu, ↓reduceIte, Finset.mem_map_equiv] at hj
  simpa [crepeauReceivedSet] using Finset.filter_subset _ _ hj

private theorem crepeauPair_snd_subset {k : ℕ} {u : Fin (3 * k) → Bool} (hu : CrepeauGood k u)
    (π : Equiv.Perm (Fin (3 * k))) : (crepeauPair k u π).2 ⊆ crepeauErasedSet u := by
  intro j hj
  simp only [crepeauPair, hu, ↓reduceIte, Finset.mem_map_equiv] at hj
  simpa [crepeauErasedSet] using Finset.filter_subset _ _ hj

private theorem crepeauPair_snd_nonempty {k : ℕ} (hk : 0 < k) {u : Fin (3 * k) → Bool}
    (hu : CrepeauGood k u) (π : Equiv.Perm (Fin (3 * k))) : (crepeauPair k u π).2.Nonempty := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le hk hu.2)
  have hne : (crepeauErasedSet (u ∘ π)).Nonempty :=
    ⟨π.symm j, by simpa [crepeauErasedSet] using hj⟩
  refine ⟨π ((crepeauErasedSet (u ∘ π)).min' hne), ?_⟩
  simp only [crepeauPair, hu, ↓reduceIte]
  exact Finset.mem_map_of_mem _ (min'_mem_crepeauFirst hk _ hne)

/-! ### Exact receiver privacy: the swap involution -/

private def crepeauBlockSwapFun (k : ℕ) (j : Fin (3 * k)) : Fin (3 * k) :=
  if _ : j.val < k then ⟨j.val + k, by omega⟩
  else if j.val < 2 * k then ⟨j.val - k, by omega⟩
  else j

private theorem crepeauBlockSwapFun_involutive (k : ℕ) :
    Function.Involutive (crepeauBlockSwapFun k) := by
  rintro ⟨j, hj⟩
  by_cases h1 : j < k
  · have h2 : ¬j + k < k := by omega
    have h3 : j + k < 2 * k := by omega
    simp [crepeauBlockSwapFun, h1, h2, h3]
  · by_cases h2 : j < 2 * k
    · have h3 : j - k < k := by omega
      simp only [crepeauBlockSwapFun, h1, h2, h3, ↓reduceDIte, ↓reduceIte, Fin.mk.injEq]
      omega
    · simp [crepeauBlockSwapFun, h1, h2]

private def crepeauBlockSwap (k : ℕ) : Equiv.Perm (Fin (3 * k)) :=
  (crepeauBlockSwapFun_involutive k).toPerm

private theorem map_blockSwap_lt (k : ℕ) :
    (Finset.univ.filter fun j : Fin (3 * k) => j.val < k).map (crepeauBlockSwap k).toEmbedding =
      Finset.univ.filter fun j : Fin (3 * k) => k ≤ j.val ∧ j.val < 2 * k := by
  ext ⟨j, hj⟩
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, crepeauBlockSwap,
    Function.Involutive.toPerm_symm, Function.Involutive.coe_toPerm, crepeauBlockSwapFun]
  split_ifs <;> simp_all <;> omega

private theorem map_blockSwap_mid (k : ℕ) :
    (Finset.univ.filter fun j : Fin (3 * k) => k ≤ j.val ∧ j.val < 2 * k).map
        (crepeauBlockSwap k).toEmbedding =
      Finset.univ.filter fun j : Fin (3 * k) => j.val < k := by
  ext ⟨j, hj⟩
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, crepeauBlockSwap,
    Function.Involutive.toPerm_symm, Function.Involutive.coe_toPerm, crepeauBlockSwapFun]
  split_ifs <;> simp_all <;> omega

private def crepeauSwapFun (k : ℕ) (p : Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool)) :
    Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool) :=
  if CrepeauGood k p.2 then (p.1, fun j => !p.2 j) else (p.1 * crepeauBlockSwap k, p.2)

private theorem crepeauSwapFun_involutive (k : ℕ) : Function.Involutive (crepeauSwapFun k) := by
  rintro ⟨π, u⟩
  by_cases hu : CrepeauGood k u
  · have hu' : CrepeauGood k (fun j => !u j) := (crepeauGood_not_iff u).mpr hu
    simp [crepeauSwapFun, hu, hu']
  · have hτ : crepeauBlockSwap k * crepeauBlockSwap k = 1 :=
      Equiv.ext fun j => crepeauBlockSwapFun_involutive k j
    simp [crepeauSwapFun, hu, mul_assoc, hτ]

private def crepeauSwap (k : ℕ) :
    Equiv.Perm (Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool)) :=
  (crepeauSwapFun_involutive k).toPerm

private theorem crepeauPair_crepeauSwap (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool)) :
    crepeauPair k (crepeauSwap k p).2 (crepeauSwap k p).1 =
      ((crepeauPair k p.2 p.1).2, (crepeauPair k p.2 p.1).1) := by
  rcases p with ⟨π, u⟩
  by_cases hu : CrepeauGood k u
  · have hu' : CrepeauGood k (fun j => !u j) := (crepeauGood_not_iff u).mpr hu
    simp only [crepeauSwap, Function.Involutive.coe_toPerm, crepeauSwapFun, hu, ↓reduceIte,
      crepeauPair, hu']
    have h1 : crepeauReceivedSet ((fun j => !u j) ∘ π) = crepeauErasedSet (u ∘ π) :=
      crepeauReceivedSet_not (u ∘ π)
    have h2 : crepeauErasedSet ((fun j => !u j) ∘ π) = crepeauReceivedSet (u ∘ π) :=
      crepeauErasedSet_not (u ∘ π)
    rw [h1, h2]
  · simp only [crepeauSwap, Function.Involutive.coe_toPerm, crepeauSwapFun, hu, ↓reduceIte,
      crepeauPair]
    rw [Equiv.Perm.mul_def, Equiv.trans_toEmbedding, ← Finset.map_map, ← Finset.map_map,
      map_blockSwap_lt, map_blockSwap_mid]

private theorem crepeauSelectSubsets_crepeauSwap (k : ℕ)
    (p : Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool)) :
    crepeauSelectSubsets k true (crepeauSwap k p).2 (crepeauSwap k p).1 =
      crepeauSelectSubsets k false p.2 p.1 := by
  simp only [crepeauSelectSubsets, crepeauPair_crepeauSwap, ↓reduceIte, Bool.false_eq_true]

/-! ### Distinguishing advantage under a coupling (via `PRHL.approxCoupled_bind_up_to_bad`) -/

private theorem advantage_map_le_of_coupling {Ω β : Type} [Fintype Ω] [Nonempty Ω] (F G : Ω → β)
    (σ : Ω ≃ Ω) (bad : Set Ω) (h : ∀ ω, ω ∉ bad → F ω = G (σ ω)) (D : β → PMF Bool) :
    (Crypto.Game.advantage (((PMF.uniformOfFintype Ω).map F).bind D)
      (((PMF.uniformOfFintype Ω).map G).bind D) : ℝ) ≤
      ((PMF.uniformOfFintype Ω).toOuterMeasure bad).toReal := by
  rw [PMF.bind_map, PMF.bind_map]
  rhl_prob_le
  refine Crypto.Game.PRHL.approxCoupled_bind_up_to_bad (· ∈ bad) (Crypto.Game.PRHL.rhl_rnd σ) ?_
  rintro ω _ rfl hω
  rw [Function.comp_apply, Function.comp_apply, h ω hω]
  rhl_step

private theorem crepeauOmega_bad_le (k : ℕ) :
    ((PMF.uniformOfFintype (CrepeauOmega k)).toOuterMeasure
      {ω | ¬CrepeauGood k ω.2.2}).toReal ≤ 2 * Real.exp (-(k : ℝ) / 6) := by
  have hmap : (PMF.uniformOfFintype (CrepeauOmega k)).map (fun ω => ω.2.2) =
      PMF.uniformOfFintype (Fin (3 * k) → Bool) := by
    rw [show (fun ω : CrepeauOmega k => ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
      ← PMF.map_comp, PMF.uniformOfFintype_prod_map_snd, PMF.uniformOfFintype_prod_map_snd]
  calc _ = ((PMF.uniformOfFintype (Fin (3 * k) → Bool)).toOuterMeasure
        {u | ¬CrepeauGood k u}).toReal := by
        rw [← hmap, PMF.toOuterMeasure_map_apply]
        rfl
    _ ≤ ((PMF.uniformOfFintype (Fin (3 * k) → Bool)).toOuterMeasure
        {u | (Finset.univ.filter fun j => u j = true).card < k ∨
          2 * k ≤ (Finset.univ.filter fun j => u j = true).card}).toReal := by
        refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ fun u hu => ?_)
        have hc : (crepeauReceivedSet u).card + (crepeauErasedSet u).card = 3 * k := by
          have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun j : Fin (3 * k) => u j = true)
          simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at this
          exact this
        simp only [Set.mem_ofPred_eq, CrepeauGood, not_and_or, not_le] at hu ⊢
        change (crepeauReceivedSet u).card < k ∨ 2 * k ≤ (crepeauReceivedSet u).card
        omega
    _ ≤ _ := crepeau_badEvent_le k

/-! ### Correctness on the good event -/

private theorem isSome_ite_some {n : ℕ} (u xs : Fin n → Bool) :
    (fun j => (if u j then some (xs j) else none).isSome) = u := by
  funext j
  cases u j <;> rfl

private theorem crepeauReceiverOutput_correct {k : ℕ} (m : Bool × Bool) (c : Bool)
    (xs : Fin (3 * k) → Bool) (π : Equiv.Perm (Fin (3 * k))) {u : Fin (3 * k) → Bool}
    (hu : CrepeauGood k u) :
    crepeauReceiverOutput k c π (fun j => if u j then some (xs j) else none)
      (crepeauMask m xs (crepeauSelectSubsets k c u π)) = if c then m.2 else m.1 := by
  have hA : ∀ j ∈ (crepeauPair k u π).1,
      (if u j then some (xs j) else none).getD false = xs j := by
    intro j hj
    have := crepeauPair_fst_subset hu π hj
    simp only [crepeauReceivedSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    simp [this]
  simp only [crepeauReceiverOutput, isSome_ite_some]
  cases c
  · simp only [crepeauSelectSubsets, crepeauMask, Bool.false_eq_true, ↓reduceIte,
      Finset.sum_congr rfl hA, add_assoc, BooleanRing.add_self, add_zero]
  · simp only [crepeauSelectSubsets, crepeauMask, ↓reduceIte, Finset.sum_congr rfl hA, add_assoc,
      BooleanRing.add_self, add_zero]

private theorem crepeauOutputs_eq_of_good {k : ℕ} (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    ∀ (ω : CrepeauOmega k), CrepeauGood k ω.2.2 → crepeauOutputs k x ω = otOutputs x
  | (xs, π, _), hu => by
    funext i
    fin_cases i
    · rfl
    · exact crepeauReceiverOutput_correct (x 0) (x 1) xs π hu

/-! ### Congruences of views -/

private theorem crepeauReceived_zero_congr {k : ℕ}
    {x x' : (i : Fin 2) → (otSpec Bool).Query () i} {ω ω' : CrepeauOmega k}
    (h : crepeauSets k x ω = crepeauSets k x' ω') :
    crepeauReceived k x ω 0 = crepeauReceived k x' ω' 0 := by
  have h1 : crepeauRealAns k x ω 0 = crepeauRealAns k x' ω' 0 := funext fun _ => rfl
  have h2 : Round.deliverMessage (spec := rabinOTSpec) (sender := (0 : Fin 2)) (receiver := 1)
      (crepeauZ k x ω) 0 = Round.deliverMessage (crepeauZ k x' ω') 0 :=
    Round.received_message_eq_of_ne (by decide) _ _
  simp only [crepeauReceived]
  rw [h, h1, h2]

private theorem crepeauReceived_one_congr {k : ℕ}
    {x x' : (i : Fin 2) → (otSpec Bool).Query () i} {ω ω' : CrepeauOmega k}
    (hans : crepeauRealAns k x ω 1 = crepeauRealAns k x' ω' 1)
    (hz : crepeauZ k x ω = crepeauZ k x' ω') :
    crepeauReceived k x ω 1 = crepeauReceived k x' ω' 1 := by
  have h2 : Round.deliverMessage (spec := rabinOTSpec) (sender := (1 : Fin 2)) (receiver := 0)
      (crepeauSets k x ω) 1 = Round.deliverMessage (crepeauSets k x' ω') 1 :=
    Round.received_message_eq_of_ne (by decide) _ _
  simp only [crepeauReceived]
  rw [hans, hz, h2]

/-! ### Sender view: the swap coupling -/

private def crepeauSenderCoupling (k : ℕ) (c : Bool) : Equiv.Perm (CrepeauOmega k) :=
  if c then Equiv.prodCongr (Equiv.refl _) (crepeauSwap k) else Equiv.refl _

private theorem crepeauGood_senderCoupling {k : ℕ} (c : Bool) {ω : CrepeauOmega k}
    (hu : CrepeauGood k ω.2.2) : CrepeauGood k (crepeauSenderCoupling k c ω).2.2 := by
  cases c
  · exact hu
  · simp only [crepeauSenderCoupling, ↓reduceIte, Equiv.prodCongr_apply, crepeauSwap,
      Function.Involutive.coe_toPerm, crepeauSwapFun, hu, Prod.map_snd]
    exact (crepeauGood_not_iff _).mpr hu

private theorem crepeauView_zero_senderCoupling (k : ℕ)
    (x x' : (i : Fin 2) → (otSpec Bool).Query () i)
    (h0 : x' 0 = x 0) (h1 : (show Bool from x' 1) = false) :
    ∀ ω : CrepeauOmega k,
      crepeauView k x (crepeauSenderCoupling k (x 1) ω) 0 = crepeauView k x' ω 0
  | (xs, π, u) => by
    have hsets : crepeauSets k x (crepeauSenderCoupling k (x 1) (xs, π, u)) =
        crepeauSets k x' (xs, π, u) := by
      cases hc : (show Bool from x 1)
      · simp [crepeauSenderCoupling, crepeauSets, hc, h1]
      · simpa [crepeauSenderCoupling, crepeauSets, hc, h1] using
          crepeauSelectSubsets_crepeauSwap k (π, u)
    have hcoin : (crepeauView k x (crepeauSenderCoupling k (x 1) (xs, π, u)) 0).coins =
        (crepeauView k x' (xs, π, u) 0).coins := by
      cases hc : (show Bool from x 1) <;>
        (simp [crepeauSenderCoupling, crepeauView, crepeauCoins, hc]; rfl)
    exact PartyView.ext h0.symm hcoin (crepeauReceived_zero_congr hsets)

/-! ### Receiver view: the flip coupling -/

private def crepeauFlipMask (k : ℕ) (b : Bool)
    (p : Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool)) (j : Fin (3 * k)) : Bool :=
  if h : CrepeauGood k p.2 ∧ (crepeauPair k p.2 p.1).2.Nonempty then
    (if j = (crepeauPair k p.2 p.1).2.min' h.2 then b else 0)
  else 0

private def crepeauShift (k : ℕ)
    (g : Equiv.Perm (Fin (3 * k)) × (Fin (3 * k) → Bool) → Fin (3 * k) → Bool) :
    Equiv.Perm (CrepeauOmega k) :=
  Function.Involutive.toPerm (fun (xs, p) => (xs + g p, p)) fun (xs, p) => by
    ext j <;> simp [add_assoc, BooleanRing.add_self]

private theorem flip_facts {k : ℕ} (hk : 0 < k) {u : Fin (3 * k) → Bool}
    (hu : CrepeauGood k u) (π : Equiv.Perm (Fin (3 * k))) :
    ∃ h : CrepeauGood k u ∧ (crepeauPair k u π).2.Nonempty,
      (crepeauPair k u π).2.min' h.2 ∈ (crepeauPair k u π).2 ∧
      (crepeauPair k u π).2.min' h.2 ∉ (crepeauPair k u π).1 ∧
      u ((crepeauPair k u π).2.min' h.2) = false := by
  refine ⟨⟨hu, crepeauPair_snd_nonempty hk hu π⟩, Finset.min'_mem _ _, ?_, ?_⟩
  · intro hA
    have h1 := crepeauPair_fst_subset hu π hA
    have h2 := crepeauPair_snd_subset hu π (Finset.min'_mem _ (crepeauPair_snd_nonempty hk hu π))
    simp only [crepeauReceivedSet, crepeauErasedSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  · have h2 := crepeauPair_snd_subset hu π (Finset.min'_mem _ (crepeauPair_snd_nonempty hk hu π))
    simpa [crepeauErasedSet] using h2

private theorem crepeauMask_flip {k : ℕ} (hk : 0 < k) (m : Bool × Bool) (c : Bool)
    (xs : Fin (3 * k) → Bool) (π : Equiv.Perm (Fin (3 * k))) {u : Fin (3 * k) → Bool}
    (hu : CrepeauGood k u) :
    crepeauMask m (xs + crepeauFlipMask k (if c then m.1 else m.2) (π, u))
        (crepeauSelectSubsets k c u π) =
      crepeauMask (if c then (false, m.2) else (m.1, false)) xs (crepeauSelectSubsets k c u π) := by
  obtain ⟨h, hB, hA, -⟩ := flip_facts hk hu π
  have hsum : ∀ (b : Bool) (T : Finset (Fin (3 * k))),
      ∑ j ∈ T, (xs + crepeauFlipMask k b (π, u)) j =
        ∑ j ∈ T, xs j + (if (crepeauPair k u π).2.min' h.2 ∈ T then b else 0) := fun b T => by
    simp only [Pi.add_apply, Finset.sum_add_distrib, crepeauFlipMask, h, and_self, ↓reduceDIte,
      Finset.sum_ite_eq']
  cases c
  · simp only [crepeauMask, crepeauSelectSubsets, Bool.false_eq_true, ↓reduceIte,
      hsum, hB, hA, add_zero, Prod.mk.injEq, true_and]
    generalize ∑ j ∈ (crepeauPair k u π).2, xs j = s
    cases m.2 <;> cases s <;> rfl
  · simp only [crepeauMask, crepeauSelectSubsets, ↓reduceIte,
      hsum, hB, hA, add_zero, Prod.mk.injEq, and_true]
    generalize ∑ j ∈ (crepeauPair k u π).2, xs j = s
    cases m.1 <;> cases s <;> rfl

private theorem crepeauView_one_flip {k : ℕ} (hk : 0 < k)
    (x x' : (i : Fin 2) → (otSpec Bool).Query () i)
    (h0 : x' 0 = if (show Bool from x 1) = true then (false, (x 0).2) else ((x 0).1, false))
    (h1 : x' 1 = x 1) (ω : CrepeauOmega k) (hu : CrepeauGood k ω.2.2) :
    crepeauView k x (crepeauShift k (crepeauFlipMask k
        (if (show Bool from x 1) = true then (x 0).1 else (x 0).2)) ω) 1 =
      crepeauView k x' ω 1 := by
  rcases ω with ⟨xs, π, u⟩
  dsimp only at hu
  obtain ⟨h, hB, hA, hu0⟩ := flip_facts hk hu π
  refine PartyView.ext h1.symm rfl (crepeauReceived_one_congr ?_ ?_)
  · funext j
    change (if u j = true then
        some ((xs + crepeauFlipMask k (if (show Bool from x 1) = true then (x 0).1 else (x 0).2)
          (π, u)) j) else none) =
      if u j = true then some (xs j) else none
    by_cases hj : u j = true
    · have hne : j ≠ (crepeauPair k u π).2.min' h.2 := by
        rintro rfl
        rw [hu0] at hj
        exact Bool.noConfusion hj
      simp [hj, crepeauFlipMask, h, hne]
    · simp [hj]
  · change crepeauMask (x 0)
        (xs + crepeauFlipMask k (if (show Bool from x 1) = true then (x 0).1 else (x 0).2) (π, u))
        (crepeauSelectSubsets k (x 1) u π) =
      crepeauMask (x' 0) xs (crepeauSelectSubsets k (x' 1) u π)
    rw [h0, h1]
    exact crepeauMask_flip hk (x 0) (x 1) xs π hu

/-! ### Ideal and real joint distributions -/

private theorem realJoint_crepeauOTProtocol (k : ℕ) (I : Finset (Fin 2))
    (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    (crepeauOTProtocol k).realJoint rabinOTWorld I x =
      (PMF.uniformOfFintype (CrepeauOmega k)).map fun ω =>
        (I.restrict (crepeauView k x ω), crepeauOutputs k x ω) := by
  rw [Protocol.realJoint, evalWith_crepeauOTProtocol, PMF.map_comp]
  rfl

private theorem eval_idealJoint_crepeauOTSim (k : ℕ) (I : Finset (Fin 2))
    (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    ProbComp.eval (idealJoint (otWorld Bool ()) I (crepeauOTSim k I) x) =
      (PMF.uniformOfFintype (CrepeauOmega k)).map fun ω =>
        (I.restrict (crepeauView k (crepeauSimInput I (I.restrict x) (I.restrict (otOutputs x)))
          ω), otOutputs x) := by
  rw [eval_idealJoint]
  simp only [otWorld, otFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure,
    PMF.pure_bind, crepeauOTSim, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind,
    PMF.pure_map]
  rfl

private theorem crepeau_coupling {k : ℕ} (hk : 0 < k) (I : Finset (Fin 2))
    (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    ∃ σ : Equiv.Perm (CrepeauOmega k), ∀ ω, ω ∉ {ω : CrepeauOmega k | ¬CrepeauGood k ω.2.2} →
      (I.restrict (crepeauView k (crepeauSimInput I (I.restrict x) (I.restrict (otOutputs x))) ω),
          otOutputs x) =
        (I.restrict (crepeauView k x (σ ω)), crepeauOutputs k x (σ ω)) := by
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · refine ⟨Equiv.refl _, fun ω hω => ?_⟩
    simp only [Set.mem_ofPred_eq, not_not] at hω
    have hx : crepeauSimInput I (I.restrict x) (I.restrict (otOutputs x)) = x := by
      funext i
      fin_cases i
      · exact dite_eq_left h0
      · exact dite_eq_left h1
    rw [hx]
    exact Prod.ext rfl (crepeauOutputs_eq_of_good x ω hω).symm
  · refine ⟨crepeauSenderCoupling k (x 1), fun ω hω => ?_⟩
    simp only [Set.mem_ofPred_eq, not_not] at hω
    refine Prod.ext (funext fun ⟨i, hi⟩ => ?_)
      (crepeauOutputs_eq_of_good x _ (crepeauGood_senderCoupling (x 1) hω)).symm
    fin_cases i
    · exact (crepeauView_zero_senderCoupling k x _ (dite_eq_left h0) (dite_eq_right h1) ω).symm
    · exact absurd hi h1
  · refine ⟨crepeauShift k (crepeauFlipMask k
      (if (show Bool from x 1) = true then (x 0).1 else (x 0).2)), fun ω hω => ?_⟩
    simp only [Set.mem_ofPred_eq, not_not] at hω
    refine Prod.ext (funext fun ⟨i, hi⟩ => ?_)
      (crepeauOutputs_eq_of_good x (crepeauShift k _ ω) hω).symm
    fin_cases i
    · exact absurd hi h0
    · refine (crepeauView_one_flip hk x _ ?_ (dite_eq_left h1) ω hω).symm
      simp only [crepeauSimInput, h0, h1, ↓reduceDIte, Finset.restrict, otOutputs]
      split_ifs with h
      · simp only [h, ↓reduceIte]
        rfl
      · simp only [h]
        rfl
  · refine ⟨Equiv.refl _, fun ω hω => ?_⟩
    simp only [Set.mem_ofPred_eq, not_not] at hω
    refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (crepeauOutputs_eq_of_good x ω hω).symm
    fin_cases i
    · exact absurd hi h0
    · exact absurd hi h1

/-! ### Statistical semi-honest security, exact receiver privacy, and round count -/

/-- Statistical semi-honest security of `crepeauOTProtocol k` in `rabinOTWorld`: for every `k : ℕ`,
every static coalition `I`, every input tuple `x`, and every (computationally unbounded)
distinguisher `D`, the semi-honest advantage against `otWorld Bool ()` with simulator
`crepeauOTSim k I` is at most `2 * exp (-k / 6)`. (At `k = 0`, the protocol leaks both messages,
and the bound holds trivially since advantage is at most `1 ≤ 2`.) -/
theorem semiHonestAdvantage_crepeauOT_le (k : ℕ) (I : Finset (Fin 2))
    (x : (s : Fin 2) → (otSpec Bool).Query () s)
    (D : ((i : I) → PartyView ((otSpec Bool).Query ()) (CrepeauCoins k) (crepeauOTSchedule k) i) ×
      ((i : Fin 2) → (otSpec Bool).Answer () i) → ProbComp Bool) :
    (semiHonestAdvantage (crepeauOTProtocol k) rabinOTWorld (otWorld Bool ()) I (crepeauOTSim k I)
      x D : ℝ) ≤ 2 * Real.exp (-(k : ℝ) / 6) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hle : semiHonestAdvantage (crepeauOTProtocol 0) rabinOTWorld (otWorld Bool ()) I
        (crepeauOTSim 0 I) x D ≤ 1 := Crypto.Game.advantage_le_one _ _
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    cast_linarith [hle]
  unfold semiHonestAdvantage
  rw [ProbComp.eval_bind, eval_idealJoint_crepeauOTSim, realJoint_crepeauOTProtocol]
  obtain ⟨σ, hσ⟩ := crepeau_coupling hk I x
  exact (advantage_map_le_of_coupling _ _ σ _ hσ _).trans (crepeauOmega_bad_le k)

/-- Exact (zero-error) privacy of the receiver's choice bit: the corrupted sender's view has the
same distribution whether the receiver's choice bit is `false` or `true`. -/
theorem crepeauOT_receiverPrivacy_exact (k : ℕ) (m₀ m₁ : Bool) :
    ((crepeauOTProtocol k).realJoint rabinOTWorld {0}
        (Fin.cases (motive := fun i => (otSpec Bool).Query () i) (m₀, m₁) (fun _ => false))).map
        Prod.fst =
      ((crepeauOTProtocol k).realJoint rabinOTWorld {0}
        (Fin.cases (motive := fun i => (otSpec Bool).Query () i) (m₀, m₁) (fun _ => true))).map
        Prod.fst := by
  rw [realJoint_crepeauOTProtocol, realJoint_crepeauOTProtocol, PMF.map_comp, PMF.map_comp]
  relabel_uniform (crepeauSenderCoupling k true) with ω
  funext ⟨i, hi⟩
  obtain rfl : i = 0 := Finset.mem_singleton.mp hi
  exact (crepeauView_zero_senderCoupling k
    (Fin.cases (motive := fun i => (otSpec Bool).Query () i) (m₀, m₁) (fun _ => true))
    (Fin.cases (motive := fun i => (otSpec Bool).Query () i) (m₀, m₁) (fun _ => false))
    rfl rfl ω).symm

/-- Statistical correctness: the outputs of `crepeauOTProtocol k` differ from the ideal outputs
with probability at most `2 * exp (-k / 6)`. -/
theorem crepeauOT_output_error_le (k : ℕ) (x : (i : Fin 2) → (otSpec Bool).Query () i) :
    (((crepeauOTProtocol k).evalWith rabinOTWorld x).toOuterMeasure
      {r | r.2 ≠ otOutputs x}).toReal ≤ 2 * Real.exp (-(k : ℝ) / 6) := by
  rw [evalWith_crepeauOTProtocol, PMF.toOuterMeasure_map_apply]
  refine le_trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ fun ω hω => ?_)) (crepeauOmega_bad_le k)
  exact fun hu => hω (crepeauOutputs_eq_of_good x ω hu)

/-- `crepeauOTProtocol k` makes exactly `3 * k` Rabin oblivious transfer calls. -/
theorem oracleRounds_crepeauOTSchedule (k : ℕ) : (crepeauOTSchedule k).oracleRounds = 3 * k := by
  have h : ∀ n, ((List.replicate n (Round.oracle () (Function.Embedding.refl (Fin 2))) ++
      [.message 1 0 (Finset (Fin (3 * k)) × Finset (Fin (3 * k))),
       .message 0 1 (Bool × Bool)] : Schedule 2 rabinOTSpec)).oracleRounds = n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (· + 1) ih
  exact h (3 * k)

end Cslib.Crypto.Protocols.MPC
