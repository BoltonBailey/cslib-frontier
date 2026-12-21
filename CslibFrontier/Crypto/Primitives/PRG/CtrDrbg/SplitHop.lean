/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# The CTR_DRBG next output: one identical-until-bad hop to a split world

This module reduces the next-output game `Cslib.CtrDrbg.nextOutput` to a bad event in a *split*
world, in which every call of the chain to the cipher is answered by a fresh uniform block.

The game is written as one program (`game`) over three interfaces: the chain's calls to the
cipher, tagged with their position in the request (`ChainQuery`); one call that draws the
observation of the run together with a fresh uniform block; and the adversary's cipher queries.
In the real world the chain and the adversary share one lazily sampled ideal cipher, which gives
the law of `nextOutput` (eager = lazy, by the simulation lemma for `IdealCipher.answer`). In the
split world (`splitHandler`), the chain's calls are answered with replacement, and the adversary's
queries at a key the chain used are answered by fresh blocks. The two worlds agree until a bad
flag, which is raised when

* the first call of a request finds its key already in use (a chain key is reused),
* a call of the chain returns an output already returned under its key (a collision inside one
  request), or
* the adversary queries a key that the chain used.

In the split world, as long as the flag is down, the challenge is a fresh uniform block that
nothing else depends on, so the real and the ideal game give the same law to every output with
the flag down. Hence the next output is close to uniform within the probability of the bad event
in the split world (`closeTo_nextOutput_splitWorld`), not twice that.

Bounding that probability is not done here. It is the next step of #10769, milestone 4c (tier B),
which uses every public definition of this module: in the split world the chain's values are
independent and uniform, so key reuse and collisions cost `C(T+1, 2)/|Block|²` and
`6T/|Block|`, and the adversary's hits are bounded by the per-key guessing theorem.

## Main definitions

* `Cslib.CtrDrbg.ChainQuery`, `Cslib.CtrDrbg.GameSpec`, `Cslib.CtrDrbg.chainProg`,
  `Cslib.CtrDrbg.game`: the next-output game as one program.
* `Cslib.CtrDrbg.ChainState`, `Cslib.CtrDrbg.splitHandler`, `Cslib.CtrDrbg.splitWorld`: the split
  world and its bad flag.

## Main results

* `Cslib.CtrDrbg.closeTo_nextOutput_splitWorld`: the real and the ideal next-output games are
  close within the probability of the bad flag in the split world.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (the difference lemma).
-/

public section

namespace Cslib.CtrDrbg

open Cslib.RandomPermutation Cslib.OracleComp Cslib.Probability
open scoped ENNReal

variable {Block O α : Type}

/-! ### The game as one program -/

/-- A call of the chain to the cipher: its position in the request, the key and the input. -/
structure ChainQuery (Block : Type) where
  /-- The position of the call in its request: `0` for the output, `1, 2, 3` for the update. -/
  pos : Fin 4
  /-- The key of the call. -/
  key : Block × Block
  /-- The counter block that is encrypted. -/
  input : Block

/-- The chain's calls to the cipher, each answered by a block. -/
abbrev ChainSpec (Block : Type) : OracleSpec (ChainQuery Block) := fun _ => Block

/-- The interface of the next-output game: the chain's calls; one call, at a run, answered by the
observation of the run and a fresh uniform block; and the adversary's cipher queries. -/
abbrev GameSpec (T : ℕ) (Block O : Type) :
    OracleSpec (ChainQuery Block ⊕ (Run T Block ⊕ IdealCipher.Query (Block × Block) Block)) :=
  ChainSpec Block ⊕ₒ ((fun _ : Run T Block => O × Block) ⊕ₒ IdealCipher.Spec (Block × Block) Block)

section Program

variable {ι : Type} {spec : OracleSpec ι}

/-- The call at position `i` of the request that starts in state `s`. -/
@[expose] def chainCall (c : Counter Block) (i : Fin 4) (s : State Block) :
    ProbOracleComp (ChainSpec Block ⊕ₒ spec) Block :=
  ProbOracleComp.query (spec := ChainSpec Block ⊕ₒ spec) (.inl ⟨i, s.key, c.next s.v i⟩)

/-- One request, `step`, as four calls to the cipher. -/
@[expose] def stepProg (c : Counter Block) (s : State Block) :
    ProbOracleComp (ChainSpec Block ⊕ₒ spec) (Block × State Block) := do
  let y ← chainCall c 0 s
  let k₁ ← chainCall c 1 s
  let k₂ ← chainCall c 2 s
  let v ← chainCall c 3 s
  pure (y, ⟨(k₁, k₂), v⟩)

/-- `T` requests, `run`, as calls to the cipher. -/
@[expose] def chainProg (c : Counter Block) :
    (T : ℕ) → State Block → ProbOracleComp (ChainSpec Block ⊕ₒ spec) (Run T Block)
  | 0, s => pure ⟨fun _ => s, Fin.elim0⟩
  | T + 1, s => do
    let p ← stepProg c s
    let r ← chainProg c T p.2
    pure ⟨Fin.cons (α := fun _ => State Block) s r.state, Fin.cons (α := fun _ => Block) p.1 r.out⟩

end Program

/-- **The next-output game as one program.** Run `T` requests and the first call of the
challenge request, draw the observation `o` of the run and a uniform block `u`, and run the
adversary on the view and the challenge output (if `real`) or `u`. -/
@[expose] def game (c : Counter Block) (T : ℕ)
    (A : View T Block O → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)
    (real : Bool) (s₀ : State Block) : ProbOracleComp (GameSpec T Block O) α := do
  let r ← chainProg c T s₀
  let y ← chainCall c 0 r.last
  let e : O × Block ← ProbOracleComp.query (spec := GameSpec T Block O) (.inr (.inl r))
  ProbOracleComp.simulate
    (fun q => ProbOracleComp.query (spec := GameSpec T Block O) (.inr (.inr q)))
    (A (r.view e.1) (if real then y else e.2))

variable [Fintype Block] [DecidableEq Block] [Nonempty Block]

/-- The observation of a run, together with an independent uniform block. -/
@[expose] noncomputable def leakDist {T : ℕ} (L : Run T Block → PMF O) (r : Run T Block) :
    PMF (O × Block) :=
  (L r).bind fun o => (PMF.uniformOfFintype Block).map (o, ·)

/-- The handler of the game from a handler of the chain's calls and one of the adversary's
queries; the observation call keeps the state. -/
@[expose] noncomputable def gameHandler {T : ℕ} {σ : Type} (L : Run T Block → PMF O)
    (chain : (q : ChainQuery Block) → StateT σ PMF Block)
    (adv : (q : IdealCipher.Query (Block × Block) Block) → StateT σ PMF Block) :
    (q : ChainQuery Block ⊕ (Run T Block ⊕ IdealCipher.Query (Block × Block) Block)) →
      StateT σ PMF (GameSpec T Block O q) :=
  sumHandler chain (sumHandler (fun r => StateT.lift (leakDist L r)) adv)

/-! ### The split world -/

/-- The state of the real and split worlds: one cache per key, shared by the chain and the
adversary, and the keys the chain has used. -/
structure ChainState (Block : Type) where
  /-- The answers recorded for each key. -/
  cache : Block × Block → Cache Block
  /-- Whether the chain has used the key. -/
  claimed : Block × Block → Bool

/-- The empty state with the flag down. -/
abbrev ChainState.init : ChainState Block × Bool := (⟨fun _ => [], fun _ => false⟩, false)

/-- A call of the chain, answered by `sample` on the cache of its key. The flag goes up when the
first call of a request finds its key's cache nonempty, or when `sample` raises it. -/
@[expose] noncomputable def chainStep
    (sample : PermQuery Block → StateT (Cache Block × Bool) PMF Block) (q : ChainQuery Block) :
    StateT (ChainState Block × Bool) PMF Block := fun (st, b) =>
  (sample (.forward q.input)
      (st.cache q.key, b || (decide (q.pos = 0) && !(st.cache q.key).isEmpty))).map
    fun (a, c, b') =>
      (a, (⟨Function.update st.cache q.key c, Function.update st.claimed q.key true⟩, b'))

/-- An adversary's query, answered by the shared lazy cipher. The flag goes up at a key that the
chain used. -/
@[expose] noncomputable def advStep (q : IdealCipher.Query (Block × Block) Block) :
    StateT (ChainState Block × Bool) PMF Block := fun (st, b) =>
  (IdealCipher.answer q st.cache).map fun (a, c) => (a, (⟨c, st.claimed⟩, b || st.claimed q.1))

/-- The split world's answer to an adversary's query: a fresh uniform block, with the flag up, at
a key that the chain used, and the shared lazy cipher otherwise. -/
@[expose] noncomputable def splitAdvStep (q : IdealCipher.Query (Block × Block) Block) :
    StateT (ChainState Block × Bool) PMF Block := fun (st, b) =>
  if st.claimed q.1 then (PMF.uniformOfFintype Block).map (·, (st, true)) else advStep q (st, b)

/-- **The split world.** The chain's calls are answered with replacement
(`RandomPermutation.forgetfulWithBad`), and the adversary's queries by `splitAdvStep`. -/
@[expose] noncomputable def splitHandler {T : ℕ} (L : Run T Block → PMF O) :
    (q : ChainQuery Block ⊕ (Run T Block ⊕ IdealCipher.Query (Block × Block) Block)) →
      StateT (ChainState Block × Bool) PMF (GameSpec T Block O q) :=
  gameHandler L (chainStep forgetfulWithBad) splitAdvStep

/-- The game of `nextOutput` run in the split world, from a uniform initial state, with its final
state and bad flag. -/
@[expose] noncomputable def splitWorld (c : Counter Block) (T : ℕ) (L : Run T Block → PMF O)
    (A : View T Block O → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)
    (real : Bool) : PMF (α × (ChainState Block × Bool)) :=
  (PMF.uniformOfFintype (State Block)).bind fun s₀ =>
    ProbOracleComp.runWith (splitHandler L) (game c T A real s₀) ChainState.init

/-! ### Eager = lazy -/

section Proofs

variable {T : ℕ} (c : Counter Block) (L : Run T Block → PMF O)
  (A : View T Block O → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)

/-- The cipher of a fixed permutation family, as a memoryless oracle for the game. -/
private noncomputable def eagerOracle (P : Block × Block → Equiv.Perm Block) :
    (q : ChainQuery Block ⊕ (Run T Block ⊕ IdealCipher.Query (Block × Block) Block)) →
      PMF (GameSpec T Block O q) :=
  sumHandler (fun q => PMF.pure (P q.key q.input))
    (sumHandler (leakDist L) fun q => PMF.pure (evalPerm (P q.1) q.2))

omit [Fintype Block] [DecidableEq Block] [Nonempty Block] in
private theorem evalWith_chainProg {ι : Type} {spec : OracleSpec ι}
    (E : Block × Block → Block → Block) (h : (q : ι) → PMF (spec q)) :
    ∀ (n : ℕ) (s : State Block),
      evalWith (sumHandler ProbComp.unifOracle
          (sumHandler (fun q : ChainQuery Block => PMF.pure (E q.key q.input)) h))
        (chainProg (spec := spec) c n s) = PMF.pure (run c E n s)
  | 0, s => rfl
  | n + 1, s => by
    simp [chainProg, stepProg, chainCall, ProbOracleComp.query, evalWith_chainProg E h n, run,
      step]

/-- The eager game: `nextOutput` is the game run against a uniform permutation family. -/
private theorem nextOutput_eq_eager (real : Bool) :
    nextOutput c T L A real =
      (PMF.uniformOfFintype (State Block)).bind fun s₀ =>
        (PMF.pi fun _ : Block × Block => PMF.uniformOfFintype (Equiv.Perm Block)).bind fun P =>
          evalWith (sumHandler ProbComp.unifOracle (eagerOracle L P)) (game c T A real s₀) := by
  rw [nextOutput, PMF.bind_comm]
  refine congrArg _ (funext fun P => congrArg _ (funext fun s₀ => ?_))
  simp only [game, eagerOracle, runWith_norm, chainCall, evalWith_chainProg c (fun K x => P K x)]
  cases real <;> simp [leakDist, pmf_norm, PMF.bind_const, step]

/-- The lazy cipher, shared by the chain and the adversary. -/
private noncomputable def lazyHandler :
    (q : ChainQuery Block ⊕ (Run T Block ⊕ IdealCipher.Query (Block × Block) Block)) →
      StateT (Block × Block → Cache Block) PMF (GameSpec T Block O q) :=
  gameHandler L (fun q => IdealCipher.answer (q.key, .forward q.input)) IdealCipher.answer

/-- The lazy game, with the permutation family completed at the end, is the eager game. -/
private theorem lazy_map_fst (real : Bool) (s₀ : State Block) :
    (ProbOracleComp.runWith (lazyHandler L) (game c T A real s₀) fun _ => []).map Prod.fst =
      (PMF.pi fun _ : Block × Block => PMF.uniformOfFintype (Equiv.Perm Block)).bind fun P =>
        evalWith (sumHandler ProbComp.unifOracle (eagerOracle L P)) (game c T A real s₀) := by
  rw [ProbOracleComp.runWith_map_fst_simulation_of_invariant (lazyHandler L)
    (fun q P => (eagerOracle L P q).map (·, P)) IdealCipher.complete
    (fun st => ∀ k, IsPartialBijection (st k)) ?_ ?_ _ _
    (fun _ => isPartialBijection_nil), IdealCipher.complete_nil]
  · exact congrArg _ (funext fun P => by
      simp [ProbOracleComp.runWith_readOnly (fun q P => eagerOracle L P q), pmf_norm, runWith_norm])
  · rintro (q | r | q) st hst a st' hmem
    · exact IdealCipher.answer_preserve_isPartialBijection _ st hst a st' hmem
    · obtain rfl : st' = st := Probability.PMF.snd_eq_of_mem_support_lift hmem
      exact hst
    · exact IdealCipher.answer_preserve_isPartialBijection q st hst a st' hmem
  · rintro (q | r | q) st hst
    · simpa [lazyHandler, gameHandler, eagerOracle, sumHandler] using
        IdealCipher.answer_complete (q.key, .forward q.input) st hst
    · simp only [lazyHandler, gameHandler, eagerOracle, sumHandler, StateT.lift, pmf_norm, PMF.map]
      exact PMF.bind_comm _ _ _
    · simpa [lazyHandler, gameHandler, eagerOracle, sumHandler] using
        IdealCipher.answer_complete q st hst

/-- The real world: the lazy cipher, with the claimed keys and the bad flag recorded. -/
private noncomputable def realHandler :
    (q : ChainQuery Block ⊕ (Run T Block ⊕ IdealCipher.Query (Block × Block) Block)) →
      StateT (ChainState Block × Bool) PMF (GameSpec T Block O q) :=
  gameHandler L (chainStep exactWithBad) advStep

/-- Forgetting the claimed keys and the flag of the real world gives the lazy game. -/
private theorem real_map_cache (real : Bool) (s₀ : State Block) :
    (ProbOracleComp.runWith (realHandler L) (game c T A real s₀) ChainState.init).map
        (fun x => (x.1, x.2.1.cache)) =
      ProbOracleComp.runWith (lazyHandler L) (game c T A real s₀) fun _ => [] := by
  refine ProbOracleComp.runWith_map_state (realHandler L) (lazyHandler L) (·.1.cache) ?_ _ _
  rintro (q | r | q) ⟨st, b⟩
  · simp only [realHandler, lazyHandler, gameHandler, sumHandler, chainStep, IdealCipher.answer]
    rw [← RandomPermutation.exactWithBad_map_fst (.forward q.input)
      (st.cache q.key, b || (decide (q.pos = 0) && !(st.cache q.key).isEmpty))]
    simp only [pmf_norm]
  · simp [realHandler, lazyHandler, gameHandler, StateT.lift, PMF.map]
  · simp [realHandler, lazyHandler, gameHandler, advStep, pmf_norm, runWith_norm]

/-! ### The hop -/

private theorem isFlagMonotone_realHandler : IsFlagMonotone (realHandler (O := O) L) := by
  rintro (q | r | q) st x hx
  · supp_cases hx [realHandler, gameHandler, chainStep] with ⟨⟨_, _, _⟩, hx, rfl⟩
    exact identicalUntilBad_exactWithBad_forgetfulWithBad.absorb_first _ (_, true) rfl _ hx
  · exact (Probability.PMF.snd_eq_of_mem_support_lift hx).symm ▸ rfl
  · supp_cases hx [realHandler, gameHandler, advStep]
    rfl

private theorem isFlagMonotone_splitHandler : IsFlagMonotone (splitHandler (O := O) L) := by
  rintro (q | r | q) st x hx
  · supp_cases hx [splitHandler, gameHandler, chainStep] with ⟨⟨_, _, _⟩, hx, rfl⟩
    exact identicalUntilBad_exactWithBad_forgetfulWithBad.absorb_second _ (_, true) rfl _ hx
  · exact (Probability.PMF.snd_eq_of_mem_support_lift hx).symm ▸ rfl
  · supp_cases hx [splitHandler, gameHandler, splitAdvStep, advStep] <;> rfl

/-- The real and the split world agree until the bad flag goes up. -/
private theorem identicalUntilBad_real_split :
    ProbOracleComp.IdenticalUntilBad (realHandler (O := O) L) (splitHandler L) FlagBad := by
  refine ProbOracleComp.IdenticalUntilBad.of_flag (isFlagMonotone_realHandler L)
    (isFlagMonotone_splitHandler L) ?_
  rintro (q | r | q) st a st'
  · simp only [realHandler, splitHandler, gameHandler, sumHandler, chainStep, PMF.map_apply]
    refine tsum_congr fun ⟨a₀, c₀, b₀⟩ => ?_
    split_ifs with h
    · obtain rfl : b₀ = false := (congrArg (fun x => x.2.2) h).symm
      cases decide (q.pos = 0) && !(st.cache q.key).isEmpty
      · exact identicalUntilBad_exactWithBad_forgetfulWithBad.agree _ (_, false)
          Bool.noConfusion a₀ (c₀, false) Bool.noConfusion
      · have h0 {m : PMF (Block × (Cache Block × Bool))} (hm : ∀ x ∈ m.support, FlagBad x.2) :
            m (a₀, c₀, false) = 0 :=
          (PMF.apply_eq_zero_iff ..).mpr fun hx => Bool.noConfusion (hm _ hx)
        simp only [Bool.false_or,
          h0 (identicalUntilBad_exactWithBad_forgetfulWithBad.absorb_first _ (_, true) rfl),
          h0 (identicalUntilBad_exactWithBad_forgetfulWithBad.absorb_second _ (_, true) rfl)]
    · rfl
  · rfl
  · by_cases hK : st.claimed q.1 <;>
      simp [realHandler, splitHandler, gameHandler, splitAdvStep, advStep, hK, PMF.map_apply]

/-! ### The challenge in the split world -/

/-- The output, or nothing once the flag is up. -/
private def kill (x : α × (ChainState Block × Bool)) : Option α :=
  if x.2.2 then none else some x.1

/-- Hide the caches of the keys that the chain used. -/
private def mask (s : ChainState Block × Bool) : ChainState Block × Bool :=
  (⟨fun K => if s.1.claimed K then [] else s.1.cache K, s.1.claimed⟩, s.2)

omit [Fintype Block] [Nonempty Block] in
private theorem mask_update (st : ChainState Block) (K : Block × Block) (c : Cache Block)
    (b : Bool) :
    mask (⟨Function.update st.cache K c, Function.update st.claimed K true⟩, b) =
      mask (⟨st.cache, Function.update st.claimed K true⟩, b) := by
  simp only [mask, Prod.mk.injEq, ChainState.mk.injEq, and_true]
  exact funext fun K' => by rcases eq_or_ne K' K with rfl | hK <;> simp [*]

/-- The split world's answers to the adversary do not read the caches of the chain's keys. -/
private theorem splitAdvStep_map_mask (q : IdealCipher.Query (Block × Block) Block)
    (s : ChainState Block × Bool) :
    (splitAdvStep q s).map (fun x => (x.1, mask x.2)) = splitAdvStep q (mask s) := by
  rcases s with ⟨st, b⟩
  by_cases hK : st.claimed q.1
  · simp [splitAdvStep, mask, hK, pmf_norm]
  · simp only [splitAdvStep, mask, hK, ↓reduceIte, advStep, IdealCipher.answer, pmf_norm,
      Bool.false_eq_true]
    refine congrArg (PMF.map · _) (funext fun x => Prod.ext rfl (Prod.ext ?_ rfl))
    simp only [ChainState.mk.injEq, and_true]
    exact funext fun K' => by rcases eq_or_ne K' q.1 with rfl | hK' <;> simp [*]

/-- A run of the split world from a state with the flag up ends with the flag up. -/
private theorem map_kill_of_flag {β : Type} (program : ProbOracleComp (GameSpec T Block O) β)
    (st : ChainState Block) :
    (ProbOracleComp.runWith (splitHandler L) program (st, true)).map kill = PMF.pure none :=
  Probability.PMF.map_eq_pure_iff.mpr fun x hx => by
    simp [kill, ProbOracleComp.runWith_invariant (splitHandler L) FlagBad
      (fun q s hs _ _ => (isFlagMonotone_splitHandler L).absorb q s hs _) program _ rfl x.1 x.2 hx]

/-- Up to the flag, the adversary's part of the split world does not read the cache of a key the
chain has claimed. -/
private theorem map_kill_runWith_splitAdvStep_update {β : Type}
    (P : ProbOracleComp (IdealCipher.Spec (Block × Block) Block) β)
    (st : ChainState Block) (K : Block × Block) (c : Cache Block) (b : Bool) :
    (ProbOracleComp.runWith splitAdvStep P
        (⟨Function.update st.cache K c, Function.update st.claimed K true⟩, b)).map kill =
      (ProbOracleComp.runWith splitAdvStep P
        (mask (⟨st.cache, Function.update st.claimed K true⟩, b))).map kill := by
  rw [← mask_update st K c b,
    ← ProbOracleComp.runWith_map_state splitAdvStep splitAdvStep mask splitAdvStep_map_mask P,
    PMF.map_comp]
  rfl

/-- **The factor-one step.** In the split world, the real and the ideal game give the same law
to the output with the flag down: the challenge is a fresh block that the adversary cannot see
through the cipher without raising the flag. -/
private theorem map_kill_splitWorld (s₀ : State Block) :
    (ProbOracleComp.runWith (splitHandler L) (game c T A true s₀) ChainState.init).map kill =
      (ProbOracleComp.runWith (splitHandler L) (game c T A false s₀) ChainState.init).map kill := by
  rw [game, game, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
    PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun ⟨r, st, b⟩ => ?_)
  cases b
  · by_cases hK : (st.cache r.last.key).isEmpty
    · have hstep : chainStep forgetfulWithBad ⟨0, r.last.key, c.next r.last.v 0⟩ (st, false) =
          (PMF.uniformOfFintype Block).map fun y => (y, (⟨Function.update st.cache r.last.key
            [(c.next r.last.v 0, y)], Function.update st.claimed r.last.key true⟩, false)) := by
        simp [chainStep, List.isEmpty_iff.mp hK, forgetfulWithBad, cachedAnswer, pmf_norm,
          PermQuery.toCacheEntry]
      simp only [chainCall, runWith_norm, splitHandler, gameHandler, sumHandler, StateT.lift, hstep,
        leakDist, pmf_norm, map_kill_runWith_splitAdvStep_update, PMF.bind_const, ↓reduceIte,
        Bool.false_eq_true]
      exact PMF.bind_comm _ _ _
    · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, PMF.map_bind, PMF.map_bind,
        Probability.PMF.bind_eq_pure_of_forall_mem_support (b := none),
        Probability.PMF.bind_eq_pure_of_forall_mem_support (b := none)] <;>
      · rintro ⟨_, st', b'⟩ hx
        supp_cases hx [chainCall, runWith_norm, splitHandler, gameHandler, chainStep,
          Bool.eq_false_iff.2 hK, decide_true, Bool.not_false, Bool.and_true, Bool.false_or]
          with ⟨⟨_, _, b₀⟩, hx, -, rfl, rfl⟩
        obtain rfl : b₀ = true :=
          identicalUntilBad_exactWithBad_forgetfulWithBad.absorb_second _ (_, true) rfl _ hx
        exact map_kill_of_flag L _ _
  · exact (map_kill_of_flag L _ st).trans (map_kill_of_flag L _ st).symm

end Proofs

variable {T : ℕ} (c : Counter Block) (L : Run T Block → PMF O)
  (A : View T Block O → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)

/-- **The CTR_DRBG next output, reduced to a bad event in the split world.** The next-output game
with the real challenge is close to the one with a uniform challenge, within the probability that
the bad flag goes up in the split world (`splitWorld`): a chain key is reused, two outputs under
one key collide inside a request, or the adversary queries a key that the chain used. -/
theorem closeTo_nextOutput_splitWorld :
    CloseTo (nextOutput c T L A true) (nextOutput c T L A false)
      ((splitWorld c T L A true).toOuterMeasure {x | FlagBad x.2}) := by
  let N (b : Bool) : PMF (α × Bool) := (PMF.uniformOfFintype (State Block)).bind fun s₀ =>
    (ProbOracleComp.runWith (realHandler L) (game c T A b s₀) ChainState.init).map
      fun x => (x.1, x.2.2)
  have hN (b : Bool) : (N b).map Prod.fst = nextOutput c T L A b := by
    simp only [N, nextOutput_eq_eager, PMF.map_bind]
    exact congrArg _ (funext fun s₀ => by simp only [← lazy_map_fst, ← real_map_cache, pmf_norm])
  have hgood (b : Bool) (a : α) : N b (a, false) = ((splitWorld c T L A b).map kill) (some a) := by
    simp only [N, splitWorld, PMF.map_bind, PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun s₀ => congrArg _ (tsum_congr fun ⟨a', st, b'⟩ => ?_)
    rcases b' with _ | _
    · by_cases ha : a = a'
      · subst ha
        simp only [kill, Bool.false_eq_true, ↓reduceIte]
        exact (identicalUntilBad_real_split L).run_apply _ _ a (st, false) Bool.false_ne_true
      · simp [kill, ha]
    · simp [kill]
  have hbad : (N true).toOuterMeasure {p | p.2 = true} =
      (splitWorld c T L A true).toOuterMeasure {x | FlagBad x.2} := by
    simp only [N, splitWorld, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
    exact tsum_congr fun s₀ => congrArg _ ((identicalUntilBad_real_split L).bad_eq _ _)
  rw [← hN, ← hN, ← hbad]
  refine (CloseTo.of_le_off_event {p | p.2 = true} fun p hb => ?_).map Prod.fst
  rcases p with ⟨a, _ | _⟩
  · simp only [hgood, splitWorld, PMF.map_bind, map_kill_splitWorld, le_refl]
  · exact absurd rfl hb

end Cslib.CtrDrbg
