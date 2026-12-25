/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.IdealCipher
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction

/-!
# The CTR_DRBG key chain and its next output in the ideal-cipher model

CTR_DRBG with AES-256, no derivation function, `ctr_len = blocklen` and no additional input
keeps a working state `(Key, V)` of a 256-bit key and a 128-bit counter block
([NIST SP 800-90A Rev. 1][BarkerKelsey2015], §10.2.1.1, pp. 50–51). A request for one output
block runs Generate (§10.2.1.5.1, pp. 55–57): step 4 increments `V` and outputs `E_Key(V)`, and
step 6 calls CTR_DRBG_Update with `provided_data = 0^seedlen` (§10.2.1.2, pp. 51-52), which
increments `V` three more times and sets `Key ‖ V` to the three encryptions. Relative to the `V`
at the start of the request, the output is `E_Key(V+1)` and the new state is
`(E_Key(V+2) ‖ E_Key(V+3), E_Key(V+4))`: four calls under one key, on four distinct counter
blocks (`step`). So the update uses `V+2 … V+4`, after the output `V+1`.

AES-256 is modelled as an ideal cipher: an independent uniform permutation of the blocks for every
key, which the adversary may query forwards and backwards (`Cslib.IdealCipher`). Keys are then
labels, so a key is a pair of blocks: `leftmost(temp, 256)` in the update is the two blocks
`E_Key(V+2) ‖ E_Key(V+3)`, and the bit order inside the key does not matter.

The next-output game (`nextOutput`) runs `T` requests from a uniform initial state, draws an
observation of the run from an arbitrary kernel `L`, and gives the adversary every counter block,
every earlier output and the observation, together with either the output of request `T` (the
challenge) or a uniform block. The adversary may then query the cipher.

## Modelling notes

* The device takes no input, so letting the adversary query the cipher only after it has seen all
  outputs and the observation loses nothing.
* The counter blocks `V` are given to the adversary in full. The bound proved downstream charges
  everything to the keys and never uses the secrecy of `V`.
* The observation `L` is any kernel on the whole run (every state and every earlier output), with
  values in a type `O`; it must not depend on the cipher at other points. Observations are
  discrete: a physical trace enters through a quantizer, such as an ADC, into `O`. The challenge
  request itself is not observed; the request that produced its key is.
* The per-key number of traces is not fixed here: `L` may observe each state any number of times.
  The hypothesis that bounds how much `L` reveals about each key, and with it the trace count,
  belongs to the theorem that bounds the game (#10769, milestone 4c).
* `Counter` abstracts the increment `V ↦ V+1 mod 2^blocklen` (step 2.1 of §10.2.1.2 and step 4.1
  of §10.2.1.5.1 with `ctr_len = blocklen`) by the four blocks it produces from one `V`, which are
  distinct. Without the derivation function, instantiation from a full-entropy seed gives a
  uniform `(Key, V)` independent of the cipher; the seed's own leakage is out of scope.

## Main definitions

* `Cslib.CtrDrbg.State`, `Cslib.CtrDrbg.Counter`: the working state and the counter increments.
* `Cslib.CtrDrbg.step`: one Generate request for one block, with its Update.
* `Cslib.CtrDrbg.Run`, `Cslib.CtrDrbg.run`: the states and outputs of `T` requests.
* `Cslib.CtrDrbg.View`, `Cslib.CtrDrbg.Run.view`: what the adversary sees besides the challenge.
* `Cslib.CtrDrbg.nextOutput`: the next-output game in the ideal-cipher model.

## References

* [E. Barker, J. Kelsey, *Recommendation for Random Number Generation Using Deterministic Random
  Bit Generators*, NIST SP 800-90A Rev. 1][BarkerKelsey2015], doi:10.6028/NIST.SP.800-90Ar1,
  §10.2.1.1, §10.2.1.2 and §10.2.1.5.1.
-/

public section

namespace Cslib.CtrDrbg

open Cslib.RandomPermutation Cslib.OracleComp Cslib.Probability

/-- The working state of CTR_DRBG with a cipher whose key is two blocks, as for AES-256: a key and
a counter block ([BarkerKelsey2015], §10.2.1.1). -/
structure State (Block : Type) where
  /-- The key, as its two halves. -/
  key : Block × Block
  /-- The counter block `V`. -/
  v : Block
  deriving DecidableEq, Fintype

instance {Block : Type} [Nonempty Block] : Nonempty (State Block) :=
  ⟨⟨(Classical.arbitrary Block, Classical.arbitrary Block), Classical.arbitrary Block⟩⟩

/-- The four counter blocks `V+1, …, V+4` that one request computes from the counter block `V` at
its start. They are distinct, as for `V ↦ V+1 mod 2^blocklen`. -/
structure Counter (Block : Type) where
  /-- `next v i` is the counter block `v + i + 1`. -/
  next : Block → Fin 4 → Block
  /-- The four counter blocks of one request are distinct. -/
  injective : ∀ v, Function.Injective (next v)

variable {Block : Type}

/-- One Generate request for one output block, followed by CTR_DRBG_Update with zero provided data
([BarkerKelsey2015], §10.2.1.5.1, steps 4 and 6; §10.2.1.2): the output `E_K(V+1)` and the new state
`(E_K(V+2), E_K(V+3)), E_K(V+4)`, for the cipher `E`. -/
@[expose] def step (c : Counter Block) (E : Block × Block → Block → Block) (s : State Block) :
    Block × State Block :=
  (E s.key (c.next s.v 0),
    ⟨(E s.key (c.next s.v 1), E s.key (c.next s.v 2)), E s.key (c.next s.v 3)⟩)

/-- The values of `T` requests: the states `state 0, …, state T` and the outputs
`out 0, …, out (T - 1)`. The output of request `T`, the challenge, is not part of it. -/
structure Run (T : ℕ) (Block : Type) where
  /-- The working state before each request. -/
  state : Fin (T + 1) → State Block
  /-- The output of each request before the last state. -/
  out : Fin T → Block

/-- Run `T` requests from the state `s` with the cipher `E`. -/
@[expose] def run (c : Counter Block) (E : Block × Block → Block → Block) :
    (T : ℕ) → State Block → Run T Block
  | 0, s => ⟨fun _ => s, Fin.elim0⟩
  | T + 1, s =>
    let r := run c E T (step c E s).2
    ⟨Fin.cons (α := fun _ => State Block) s r.state,
      Fin.cons (α := fun _ => Block) (step c E s).1 r.out⟩

/-- The last state of a run, from which the challenge request starts. -/
abbrev Run.last {T : ℕ} (r : Run T Block) : State Block := r.state (Fin.last T)

/-- What the adversary sees besides the challenge: every counter block, every earlier output and
the observation. -/
structure View (T : ℕ) (Block O : Type) where
  /-- The counter block of each state of the run. -/
  counters : Fin (T + 1) → Block
  /-- The output of each request before the challenge. -/
  outputs : Fin T → Block
  /-- The observation of the run. -/
  obs : O

/-- The adversary's view of a run `r` with observation `o`. -/
@[expose] def Run.view {T : ℕ} {O : Type} (r : Run T Block) (o : O) : View T Block O :=
  ⟨fun j => (r.state j).v, r.out, o⟩

variable [Fintype Block] [DecidableEq Block] [Nonempty Block]

/-- **The CTR_DRBG next-output game in the ideal-cipher model.** A uniform permutation of the
blocks for each key is the cipher and the initial state is uniform. The game runs `T` requests,
draws the observation `o` of the run from `L`, and gives the adversary the view of the run and
`o`, together with the output of request `T` if `real` and a uniform block otherwise. The
adversary may use private coins and query the cipher forwards and backwards, with no bound on its
queries here. -/
@[expose] noncomputable def nextOutput {O α : Type} (c : Counter Block) (T : ℕ)
    (L : Run T Block → PMF O)
    (A : View T Block O → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)
    (real : Bool) : PMF α := do
  let P ← PMF.pi fun _ : Block × Block => PMF.uniformOfFintype (Equiv.Perm Block)
  let s₀ ← PMF.uniformOfFintype (State Block)
  let r := run c (fun K x => P K x) T s₀
  let o ← L r
  let ch ← if real then PMF.pure (step c (fun K x => P K x) r.last).1
    else PMF.uniformOfFintype Block
  evalWith (sumHandler ProbComp.unifOracle fun q => PMF.pure (evalPerm (P q.1) q.2))
    (A (r.view o) ch)

end Cslib.CtrDrbg
