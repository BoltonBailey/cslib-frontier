/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Coins
public import CslibFrontier.Crypto.Computational.Signature.Bridge
public import CslibFrontier.Crypto.Computational.TreeSignature
public import CslibFrontier.Languages.Probabilistic.Iteration
public import Mathlib.Data.Nat.Pairing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Tree signatures: from pseudorandom to random coins

The first step of the security proof of stateless tree signatures ([BonehShoup2023],
Section 14.6.3, proof of Theorem 14.6, "we first replace the PRF `F` with a random function").
The tree scheme over an indexed scheme `S` at parameter `n` draws its node coins from a
pseudorandom function `F` keyed at `N n` bits (`prfCoins F`). The EUF-CMA game against it
(`treeGame`, the typed `eufCmaExperiment` of the certificate-free `treeScheme`, which has the law of
`eufCmaGame` of `TreeSignature.scheme`) is compared with the same game where the coins come from a
uniform random function on `N n` bits (`treeIdealGame`).

The coin adversary `treeCoinAdversary` runs the forger inside `coinRealGame` and `coinIdealGame`:
it derives the root key and every node key and signature by
coin requests, so under the real coin oracle it plays `treeGame` and under the ideal one
`treeIdealGame`, exactly (`eval_coinRealGame_treeCoinAdversary`,
`eval_coinIdealGame_treeCoinAdversary`). Its parameter is the PRF's, `N n`, so it recovers `n`
with an inverse `inv` of `N` and plays nothing at parameters outside the range of `N`. Pairing `n`
with any polynomial-time budget (`coinParam`) supplies an injective schedule `N` strictly above the
budget together with a polynomial-time bounded-search left inverse (`coinParamInv`).

## Main definitions

* `Cslib.Crypto.TreeSignature.treeScheme`: the typed tree scheme at `n` with a coin function and
  a key distribution, without certificates.
* `Cslib.Crypto.TreeSignature.treeGame`, `Cslib.Crypto.TreeSignature.treeGameWith`,
  `Cslib.Crypto.TreeSignature.tableCoins`, `Cslib.Crypto.TreeSignature.treeIdealGame`: the forging
  experiments with pseudorandom and random coins.
* `Cslib.Crypto.TreeSignature.coinRequest`, `Cslib.Crypto.TreeSignature.nodeKeyO`,
  `Cslib.Crypto.TreeSignature.signAtO`, `Cslib.Crypto.TreeSignature.certifyO`,
  `Cslib.Crypto.TreeSignature.signO`, `Cslib.Crypto.TreeSignature.simulateTreeGame`,
  `Cslib.Crypto.TreeSignature.treeCoinAdversary`: the tree algorithms with coins from an oracle,
  and the coin adversary.
* `Cslib.Crypto.TreeSignature.coinParam`, `Cslib.Crypto.TreeSignature.coinParamInv`: injective
  polynomial-time PRF parameter schedule strictly above a given budget, and its bounded-search
  left inverse.

## Main results

* `Cslib.Crypto.TreeSignature.eufCmaGame_scheme`: the scheme's game has the law of `treeGame`.
* `Cslib.Crypto.TreeSignature.evalDet_simulateTreeGame`: with deterministic coins (`evalDet`),
  the simulated game is the tree game under any secret (`treeGameWith`), which depends on the
  coins at that secret only (`treeGameWith_congr`).
* `Cslib.Crypto.TreeSignature.eval_coinRealGame_treeCoinAdversary`,
  `Cslib.Crypto.TreeSignature.eval_coinIdealGame_treeCoinAdversary`: the exact simulation.
* `Cslib.Crypto.TreeSignature.succProbability_treeGame_le`,
  `Cslib.Crypto.TreeSignature.succProbability_treeGame_le_prf`: the hybrid bound by the coin-game
  and PRF advantages at `N n`.
* `Cslib.Crypto.TreeSignature.isOraclePPT_treeCoinAdversary`: the coin adversary is strict oracle
  PPT, built from `isOraclePPTOn_certifyO`, `isOraclePPTOn_signO`, `isOraclePPTOn_simulateTreeGame`,
  and the output bounds `savedCoinBudget` and `sigBound`.
* `Cslib.Crypto.TreeSignature.exists_negligible_treeGame_le`,
  `Cslib.Crypto.TreeSignature.exists_negligible_treeGame_coinParam_le`: for a pseudorandom function,
  the forging probability with pseudorandom coins exceeds that with random coins by a negligible
  function.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 14.6.3.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace TreeSignature

variable (S : IndexedSignatureScheme) (T : S.Seeded) (depth keyLen : ℕ → ℕ)

/-! ### The forging games -/

/-- The tree algorithms with the coin function `coins` at parameter `n`, keys drawn from `keys`
and verification restricted to `n`-bit messages: the typed scheme of `TreeSignature.scheme` at
`n`, stated without certificates so that random coins may be substituted. -/
@[expose] noncomputable def treeScheme (coins : List Bool → List Bool → ℕ → List Bool) (n : ℕ)
    (keys : ProbComp (List Bool × List Bool)) :
    Signature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) :=
  Signature.Scheme.restrict ⟨keys, sign S T coins depth, verify S depth⟩ (·.length == n)

/-- The EUF-CMA experiment of the tree scheme with a coin function, played by the word forger at
`n`. -/
@[expose] noncomputable def treeGame (coins : List Bool → List Bool → ℕ → List Bool)
    (adversary : Forger) (n : ℕ) : Experiment :=
  (treeScheme S T depth coins n (keyGen S T coins keyLen n)).eufCmaExperiment (adversary.toTyped n)

/-- The tree game with a fixed secret `k`. -/
@[expose] noncomputable def treeGameWith (coins : List Bool → List Bool → ℕ → List Bool)
    (k : List Bool) (adversary : Forger) (n : ℕ) : Experiment :=
  (treeScheme S T depth coins n (pure (encProd encUnary encBits (n, (nodeKey S T coins n k []).1),
    encProd encUnary encBits (n, k)))).eufCmaExperiment (adversary.toTyped n)

/-- The tree game samples the secret and plays `treeGameWith`. -/
theorem eval_treeGame (coins : List Bool → List Bool → ℕ → List Bool) (adversary : Forger)
    (n : ℕ) :
    ProbComp.eval (treeGame S T depth keyLen coins adversary n) =
      (BitString.uniformList (keyLen n)).bind fun k =>
        ProbComp.eval (treeGameWith S T depth coins k adversary n) := by
  simp only [pmf_norm, treeGame, treeGameWith, treeScheme, Signature.Scheme.restrict, keyGen,
    forgeExperiment, BitString.eval_sampleList]

/-- The scheme's EUF-CMA game is `treeGame`. -/
theorem eufCmaGame_scheme {coins : List Bool → List Bool → ℕ → List Bool}
    (hcoins : ComputableInPolyTime
      (fun ((k, input, length) : List Bool × List Bool × ℕ) => coins k input length)
      (encProd encBits (encProd encBits encUnary)) encBits)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcap : ∀ n, 2 ≤ S.capacity n) (hdepth_pos : ∀ n, 1 ≤ depth n) (adversary : Forger) (n : ℕ) :
    ProbComp.eval
        ((scheme S T coins keyLen depth hcoins hkeyLen hdepth hcap hdepth_pos).eufCmaGame
          adversary n) =
      ProbComp.eval (treeGame S T depth keyLen coins adversary n) :=
  (Forger.eval_eufCmaExperiment_restrict_toTyped
    ⟨keyGen S T coins keyLen n, sign S T coins depth, verify S depth⟩ (·.length == n)
    adversary n).symm

/-- Coins read from a random function on `N` bits at the padded request, ignoring the key. -/
@[expose] def tableCoins (N : ℕ) (table : BitString N → BitString N) (_k x : List Bool) (L : ℕ) :
    List Bool :=
  (randomFunctionOracle N table (padRequest N x)).take L

variable (N : ℕ → ℕ)

/-- The tree game with coins from a uniform random function on `N n` bits. -/
@[expose] noncomputable def treeIdealGame (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let table ← ProbComp.uniform (BitString (N n) → BitString (N n))
  treeGameWith S T depth (tableCoins (N n) table) [] adversary n

/-! ### The tree algorithms with coins from an oracle -/

/-- Request `L` coins for `x` from the coin oracle, keeping at most `L` bits. -/
@[expose] def coinRequest (x : List Bool) (L : ℕ) : FunctionOracleComp Unit (List Bool) :=
  List.take L <$> ProbOracleComp.query ((), encProd encBits encUnary (x, L))

/-- The key pair of node `path`, from requested coins. -/
@[expose] def nodeKeyO (n : ℕ) (path : List Bool) : FunctionOracleComp Unit
    (List Bool × List Bool) :=
  T.keyGenWith n <$> coinRequest (keyInput path) (T.keyGenBudget n)

/-- The signature of `msg` at index `u` by node `path` holding `sk`, from requested coins. -/
@[expose] def signAtO (path sk : List Bool) (u : ℕ) (msg : List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  T.signWith sk u msg <$> coinRequest (signInput path u) (T.signBudget sk u msg)

/-- One step of the chain along `leaf`: the next bit is the one after the current path. -/
@[expose] def certifyStepO (n : ℕ) (leaf : List Bool) (state : CertState) :
    FunctionOracleComp Unit CertState := do
  let ⟨node, (_, sk), certs⟩ := state
  let bit := leaf.getD node.length false
  let child ← nodeKeyO S T n (node ++ [bit])
  let σ ← signAtO S T node sk bit.toNat child.1
  return ⟨node ++ [bit], child, certs ++ [(child.1, σ)]⟩

/-- Certify the path to the parent of `leaf`, a leaf of depth `depth n`. -/
@[expose] def certifyO (n : ℕ) (leaf : List Bool) : FunctionOracleComp Unit CertState := do
  let root ← nodeKeyO S T n []
  OracleComp.iterate (depth n - 1) (certifyStepO S T n leaf) ⟨[], root, []⟩

/-- Sign `msg`: when `msg` has length `n`, sample a uniform leaf, certify the chain to its parent,
and sign `msg` there; otherwise return `[]`. -/
@[expose] noncomputable def signO (n : ℕ) (msg : List Bool) : FunctionOracleComp Unit (List Bool) :=
  if msg.length = n then do
    let leaf ← ProbOracleComp.sample (BitString.sampleList (depth n))
    let ⟨node, (_, sk), certs⟩ ← certifyO S T depth n leaf
    let σ ← signAtO S T node sk (leaf.getLastD false).toNat msg
    return encodeSignature leaf certs σ
  else
    pure []

/-- The signing handler of the simulated game: sign through the coin oracle and log the
message. -/
@[expose] noncomputable def signHandler (n : ℕ) (request : Unit × List Bool) :
    StateT (List (List Bool)) (FunctionOracleComp Unit) (List Bool) := fun queried => do
  let sig ← signO S T depth n request.2
  return (sig, request.2 :: queried)

/-- The tree game at parameter `n`, played against the coin oracle. -/
@[expose] noncomputable def simulateTreeGame (adversary : Forger) (n : ℕ) :
    FunctionOracleComp Unit Bool := do
  let root ← nodeKeyO S T n []
  let pk := encProd encUnary encBits (n, root.1)
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (signHandler S T depth n)) (adversary n pk)).run []
  let ⟨⟨msg, sig⟩, queried⟩ := out
  return (msg.length == n) && !queried.contains msg && verify S depth pk msg sig

/-- The coin adversary: at the PRF's parameter `M`, recover `n` with `inv` and simulate the tree
game there; outside the range of `N`, output `false`. -/
noncomputable def treeCoinAdversary (inv : ℕ → ℕ) (adversary : Forger) : OracleDistinguisher :=
  fun M _ => if N (inv M) = M then simulateTreeGame S T depth adversary (inv M) else pure false

/-! ### Exact simulation with deterministic coins -/

section Deterministic

variable {S T depth}

/-- The coin function read off a deterministic coin oracle on request words. -/
@[expose] def coinsOf (c : List Bool → List Bool) (_k x : List Bool) (L : ℕ) : List Bool :=
  c (encProd encBits encUnary (x, L))

/-- The law of an oracle program whose coin requests are answered by the deterministic function
`c` on request words, with fresh private coins. -/
noncomputable def evalDet (c : List Bool → List Bool) {α : Type}
    (program : FunctionOracleComp Unit α) :
    PMF α :=
  OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
    (fun r : Unit × List Bool => PMF.pure (c r.2))) program

variable (c : List Bool → List Bool)

@[simp] theorem evalDet_pure {α : Type} (a : α) :
    evalDet c (pure a : FunctionOracleComp Unit α) = PMF.pure a := by rfl

@[simp] theorem evalDet_bind {α β : Type} (program : FunctionOracleComp Unit α)
    (next : α → FunctionOracleComp Unit β) :
    evalDet c (program >>= next) = (evalDet c program).bind fun a => evalDet c (next a) :=
  OracleComp.evalWith_bind _ _ _

@[simp] theorem evalDet_map {α β : Type} (f : α → β) (program : FunctionOracleComp Unit α) :
    evalDet c (f <$> program) = (evalDet c program).map f :=
  OracleComp.evalWith_map _ _ _

@[simp] theorem evalDet_query (request : Unit × List Bool) :
    evalDet c (ProbOracleComp.query request) = PMF.pure (c request.2) :=
  OracleComp.evalWith_query _ _

@[simp] theorem evalDet_sample {α : Type} (program : ProbComp α) :
    evalDet c (ProbOracleComp.sample program) = ProbComp.eval program := by
  simp only [evalDet, ProbComp.eval, OracleComp.evalWith_eq_interpret,
    ProbOracleComp.interpret_sample]

variable {c} (hc : ∀ x L, (c (encProd encBits encUnary (x, L))).length ≤ L)

include hc in
theorem evalDet_coinRequest (x : List Bool) (L : ℕ) :
    evalDet c (coinRequest x L) = PMF.pure (coinsOf c [] x L) := by
  simp only [coinRequest, evalDet_map, evalDet_query, PMF.pure_map, coinsOf,
    List.take_of_length_le (hc x L)]

include hc in
theorem evalDet_nodeKeyO (n : ℕ) (k path : List Bool) :
    evalDet c (nodeKeyO S T n path) = PMF.pure (nodeKey S T (coinsOf c) n k path) := by
  simp only [nodeKeyO, evalDet_map, evalDet_coinRequest hc, PMF.pure_map, nodeKey, coinsOf]

include hc in
theorem evalDet_signAtO (k path sk : List Bool) (u : ℕ) (msg : List Bool) :
    evalDet c (signAtO S T path sk u msg) = PMF.pure (signAt S T (coinsOf c) k path sk u msg) := by
  simp only [signAtO, evalDet_map, evalDet_coinRequest hc, PMF.pure_map, signAt, coinsOf]

include hc in
/-- With deterministic coins, the oracle signer is the signer of the tree scheme under any secret
key word `(n, k)`: the coins do not depend on `k`. -/
theorem evalDet_signO (n : ℕ) (k msg : List Bool) :
    evalDet c (signO S T depth n msg) =
      ProbComp.eval (sign S T (coinsOf c) depth (encProd encUnary encBits (n, k)) msg) := by
  by_cases hmsg : msg.length = n
  · simp only [signO, sign, keyDecoder.decode_enc, hmsg, ↓reduceIte, evalDet_bind, evalDet_pure,
      evalDet_sample, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun leaf hleaf => ?_
    have hlen := BitString.length_of_mem_support_uniformList hleaf
    have hiter (m : ℕ) (hm : m ≤ leaf.length) :
        (certify S T (coinsOf c) n k (leaf.take m)).node = leaf.take m ∧
        evalDet c (OracleComp.iterate m (certifyStepO S T n leaf)
          ⟨[], nodeKey S T (coinsOf c) n k [], []⟩) =
          PMF.pure (certify S T (coinsOf c) n k (leaf.take m)) := by
      induction m with
      | zero => exact ⟨rfl, rfl⟩
      | succ m ih =>
        rw [List.take_succ_eq_append_getElem (by omega), certify_append, OracleComp.iterate_succ]
        simp [(ih (by omega)).2, certifyStepO, evalDet_nodeKeyO hc n k, evalDet_signAtO hc k,
          certifyStep, (ih (by omega)).1, Nat.min_eq_left (by omega : m ≤ leaf.length),
          List.getElem?_eq_getElem (by omega : m < leaf.length)]
    simp [certifyO, evalDet_nodeKeyO hc n k, (hiter (depth n - 1) (by omega)).2,
      evalDet_signAtO hc k, signWithLeaf, List.dropLast_eq_take, hlen]
  · simp only [signO, sign, keyDecoder.decode_enc, hmsg, ↓reduceIte, pmf_norm, evalDet_pure]

include hc in
/-- With deterministic coins, the simulated game is the tree game under any secret `k`. -/
theorem evalDet_simulateTreeGame (adversary : Forger) (n : ℕ) (k : List Bool) :
    evalDet c (simulateTreeGame S T depth adversary n) =
      ProbComp.eval (treeGameWith S T depth (coinsOf c) k adversary n) := by
  simp only [pmf_norm, treeGameWith, Forger.eval_eufCmaExperiment_toTyped, simulateTreeGame,
    evalDet_bind, evalDet_pure, evalDet_nodeKeyO hc n k, ProbOracleComp.eval_run_interpret,
    treeScheme, Signature.Scheme.restrict_keyGen, Signature.Scheme.restrict_verify]
  refine congrArg₂ PMF.bind ?_ (funext fun ⟨⟨msg, _⟩, _⟩ => by cases msg.length == n <;> simp)
  rw [evalDet, OracleComp.map_run_interpret (OracleComp.isMonadHom_evalWith _)]
  refine congrArg (fun h => (OracleComp.interpret (m := StateT (List (List Bool)) PMF) h
    (adversary n _)).run []) (funext fun q => funext fun state => ?_)
  rcases q with _ | request
  · rfl
  · simp only [signHandler, OracleComp.evalWith_bind, OracleComp.evalWith_pure]
    rw [← evalDet, evalDet_signO hc n k]
    by_cases hmsg : request.2.length = n <;> simp only [OracleComp.sumHandler,
      SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn,
      Signature.Scheme.restrict, sign, keyDecoder.decode_enc, hmsg, beq_iff_eq, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure]
    rfl

end Deterministic

/-! ### The tree game depends on the coins at the secret only -/

section Congr

variable {S T depth}
variable {coins coins' : List Bool → List Bool → ℕ → List Bool} {k k' : List Bool}
  (h : ∀ x L, coins k x L = coins' k' x L)

include h in
theorem nodeKey_congr (n : ℕ) (path : List Bool) :
    nodeKey S T coins n k path = nodeKey S T coins' n k' path := by
  simp only [nodeKey, h]

include h in
theorem signAt_congr (path sk : List Bool) (u : ℕ) (msg : List Bool) :
    signAt S T coins k path sk u msg = signAt S T coins' k' path sk u msg := by
  simp only [signAt, h]

include h in
theorem certify_congr (n : ℕ) (bits : List Bool) :
    certify S T coins n k bits = certify S T coins' n k' bits := by
  simp only [certify, nodeKey_congr h, show certifyStep S T coins n k = certifyStep S T coins' n k'
    from funext₂ fun _ _ => by simp only [certifyStep, nodeKey_congr h, signAt_congr h]]

include h in
theorem signWithLeaf_congr (n : ℕ) (leaf msg : List Bool) :
    signWithLeaf S T coins n k leaf msg = signWithLeaf S T coins' n k' leaf msg := by
  simp only [signWithLeaf, certify_congr h, signAt_congr h]

include h in
theorem sign_congr (n : ℕ) (msg : List Bool) :
    sign S T coins depth (encProd encUnary encBits (n, k)) msg =
      sign S T coins' depth (encProd encUnary encBits (n, k')) msg := by
  simp only [sign, keyDecoder.decode_enc, signWithLeaf_congr h]

include h in
/-- The tree game under a secret depends on the coins at that secret only. -/
theorem treeGameWith_congr (adversary : Forger) (n : ℕ) :
    ProbComp.eval (treeGameWith S T depth coins k adversary n) =
      ProbComp.eval (treeGameWith S T depth coins' k' adversary n) := by
  simp only [treeGameWith, treeScheme, Forger.eval_eufCmaExperiment_toTyped,
    Signature.Scheme.restrict, pure_bind, nodeKey_congr h]
  congr 5
  funext request queried
  simp only [SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, sign_congr h]

omit h in
/-- Since `tableCoins` ignores the secret key, `treeGame` with `tableCoins` has the same law as
`treeGameWith` at `[]` for any key-length schedule. -/
theorem eval_treeGame_tableCoins (keyLen : ℕ → ℕ) (M : ℕ) (table : BitString M → BitString M)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (treeGame S T depth keyLen (tableCoins M table) adversary n) =
      ProbComp.eval (treeGameWith S T depth (tableCoins M table) [] adversary n) :=
  (eval_treeGame S T depth keyLen _ adversary n).trans <| (congrArg (PMF.bind _) <| funext fun k =>
    treeGameWith_congr (coins := tableCoins M table) (coins' := tableCoins M table) (k := k)
      (k' := []) (fun _ _ => rfl) adversary n).trans (PMF.bind_const _ _)

end Congr

/-! ### The coin games of the coin adversary -/

section Games

variable {S T depth N}
variable (family : List Bool → List Bool → List Bool) {inv : ℕ → ℕ} (hinv : ∀ n, inv (N n) = n)

include hinv in
/-- The coin adversary at `N n` plays the simulated game at `n`. -/
theorem treeCoinAdversary_apply (adversary : Forger) (n : ℕ) (aux : List Bool) :
    treeCoinAdversary S T depth N inv adversary (N n) aux =
      simulateTreeGame S T depth adversary n := by
  simp only [treeCoinAdversary, hinv n, ite_true]

/-- Evaluating against a stateless deterministic coin oracle is `evalDet`. -/
theorem eval_interpret_eq_evalDet (c : List Bool → List Bool) {α : Type}
    (program : FunctionOracleComp Unit α) :
    ProbComp.eval (OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifFin (fun request : Unit × List Bool =>
        pure (c request.2))) program) = evalDet c program := by
  simp only [ProbOracleComp.eval_interpret, evalDet, OracleComp.evalWith_eq_interpret,
    ProbComp.eval_pure]

private theorem evalDet_simulateTreeGame_of_take {c : List Bool → List Bool}
    {coins : List Bool → List Bool → ℕ → List Bool} {k : List Bool} (adversary : Forger) (n : ℕ)
    (heq : ∀ x L, c (encProd encBits encUnary (x, L)) = coins k x L)
    (hlen : ∀ x L, (coins k x L).length ≤ L) :
    evalDet c (simulateTreeGame S T depth adversary n) =
      ProbComp.eval (treeGameWith S T depth coins k adversary n) :=
  (evalDet_simulateTreeGame (fun x L => heq x L ▸ hlen x L) adversary n k).trans
    (treeGameWith_congr heq adversary n)

include hinv in
/-- **Real coins**: the coin adversary in the real coin game at `N n` plays the tree game with
coins `prfCoins family`. -/
theorem eval_coinRealGame_treeCoinAdversary (adversary : Forger) (n : ℕ) :
    ProbComp.eval (coinRealGame family (treeCoinAdversary S T depth N inv adversary) (N n)) =
      ProbComp.eval (treeGame S T depth N (prfCoins family) adversary n) := by
  simp only [coinRealGame, ProbOracleComp.run, ProbComp.eval_bind, BitString.eval_sampleList,
    treeCoinAdversary_apply hinv adversary, eval_interpret_eq_evalDet, eval_treeGame]
  exact congrArg (PMF.bind _) <| funext fun _ => evalDet_simulateTreeGame_of_take adversary n
    (fun _ _ => by simp only [coinOracle, coinRequestDecoder.decode_enc])
    fun _ _ => List.length_take_le _ _

include hinv in
/-- **Random coins**: the coin adversary in the ideal coin game at `N n` plays the tree game with
coins from a uniform random function on `N n` bits. -/
theorem eval_coinIdealGame_treeCoinAdversary (adversary : Forger) (n : ℕ) :
    ProbComp.eval (coinIdealGame (treeCoinAdversary S T depth N inv adversary) (N n)) =
      ProbComp.eval (treeIdealGame S T depth N adversary n) := by
  simp only [coinIdealGame, ProbOracleComp.run, treeIdealGame, ProbComp.eval_bind,
    treeCoinAdversary_apply hinv adversary, eval_interpret_eq_evalDet]
  exact congrArg (PMF.bind _) <| funext fun _ => evalDet_simulateTreeGame_of_take adversary n
    (fun _ _ => by simp only [randomCoinOracle, coinRequestDecoder.decode_enc, tableCoins])
    fun _ _ => List.length_take_le _ _

end Games

/-! ### The hybrid bound -/

section Bound

variable {S T depth N}

variable (family : List Bool → List Bool → List Bool) {inv : ℕ → ℕ} (hinv : ∀ n, inv (N n) = n)

include hinv in
/-- **From pseudorandom to random coins**: the forging probability against the tree scheme with
coins from `family` is at most the forging probability with coins from a random function, plus the
coin-game advantage of `treeCoinAdversary` at the PRF's parameter `N n`. -/
theorem succProbability_treeGame_le (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (treeGame S T depth N (prfCoins family) adversary n)) ≤
      Game.succProbability (ProbComp.eval (treeIdealGame S T depth N adversary n)) +
        Game.advantage
          (ProbComp.eval (coinRealGame family (treeCoinAdversary S T depth N inv adversary) (N n)))
          (ProbComp.eval (coinIdealGame (treeCoinAdversary S T depth N inv adversary) (N n))) := by
  rw [eval_coinRealGame_treeCoinAdversary family hinv, eval_coinIdealGame_treeCoinAdversary hinv]
  exact Game.succProbability_le_add_of_advantage_le le_rfl

include hinv in
/-- **From pseudorandom to random coins, in PRF advantage**: the hybrid loss equals the PRF
distinguishing advantage of `coinDistinguisher (treeCoinAdversary …)` at `N n`. -/
theorem succProbability_treeGame_le_prf (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (treeGame S T depth N (prfCoins family) adversary n)) ≤
      Game.succProbability (ProbComp.eval (treeIdealGame S T depth N adversary n)) +
        Game.advantage
          (ProbComp.eval (prfRealGame id family
            (coinDistinguisher (treeCoinAdversary S T depth N inv adversary)) (N n)))
          (ProbComp.eval (prfIdealGame id id
            (coinDistinguisher (treeCoinAdversary S T depth N inv adversary)) (N n))) := by
  rw [← eval_coinRealGame, ← eval_coinIdealGame]
  exact succProbability_treeGame_le family hinv adversary n

end Bound

/-! ### Efficiency of the coin adversary -/

section Efficiency

variable {S T depth N}

/-- A coin request with efficiently computed request and count is strict oracle PPT. -/
theorem isOraclePPTOn_coinRequest {γ : Type} {enc : γ ↪ List Bool} {x : γ → List Bool}
    {L : γ → ℕ} (hx : ComputableInPolyTime x enc encBits)
    (hL : ComputableInPolyTime L enc encUnary) :
    IsOraclePPTOn enc encBits (fun a => coinRequest (x a) (L a)) :=
  IsOraclePPTOn.query_take () (hx.prod hL).encoding_comp hL

/-- Deriving a node key is strict oracle PPT. -/
theorem isOraclePPTOn_nodeKeyO {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ}
    {path : γ → List Bool} (hn : ComputableInPolyTime n enc encUnary)
    (hpath : ComputableInPolyTime path enc encBits) :
    IsOraclePPTOn enc (encProd encBits encBits) (fun a => nodeKeyO S T (n a) (path a)) := by
  have _ := T.keyGenBudget_polyTime
  have _ := T.keyGenWith_polyTime
  realize_ppt [nodeKeyO, coinRequest, keyInput]

/-- Deriving a node signature is strict oracle PPT. -/
theorem isOraclePPTOn_signAtO {γ : Type} {enc : γ ↪ List Bool} {path sk msg : γ → List Bool}
    {u : γ → ℕ} (hpath : ComputableInPolyTime path enc encBits)
    (hsk : ComputableInPolyTime sk enc encBits) (hu : ComputableInPolyTime u enc encUnary)
    (hmsg : ComputableInPolyTime msg enc encBits) :
    IsOraclePPTOn enc encBits (fun a => signAtO S T (path a) (sk a) (u a) (msg a)) := by
  have _ := T.signBudget_polyTime
  have _ := T.signWith_polyTime
  realize_ppt [signAtO, coinRequest, signInput]

attribute [local fun_prop] isOraclePPTOn_coinRequest isOraclePPTOn_nodeKeyO isOraclePPTOn_signAtO

/-! #### Polynomial bounds on derived keys and signatures -/

section Bounds

-- Constants of the polynomial bounds on the seeded algorithms: output lengths of `keyGenWith`
-- and `signWith`, and the budgets.
variable {ck dk cb db cs ds cB dB : ℕ}
  (hkg : ∀ n coins, (encProd encBits encBits (T.keyGenWith n coins)).length ≤
    ck * ((encProd encUnary encBits (n, coins)).length + 1) ^ dk)
  (hkb : ∀ n, T.keyGenBudget n ≤ cb * (n + 1) ^ db)
  (hsg : ∀ sk u msg coins, (T.signWith sk u msg coins).length ≤
    cs * ((encProd (encProd encBits (encProd encUnary encBits)) encBits
      ((sk, u, msg), coins)).length + 1) ^ ds)
  (hsb : ∀ sk u msg, T.signBudget sk u msg ≤
    cB * ((encProd encBits (encProd encUnary encBits) (sk, u, msg)).length + 1) ^ dB)

/-- A bound on a derived signature by a node whose secret key has length at most `K`, at an index
at most `1`, on a message of length at most `L`. -/
@[expose] def sigBound (cs ds cB dB K L : ℕ) : ℕ :=
  cs * (2 * (2 * K + L + 4) + cB * (2 * K + L + 5) ^ dB + 2) ^ ds

theorem computableInPolyTime_sigBound (cs ds cB dB : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => sigBound cs ds cB dB p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  realize_ppt [sigBound]

/-- A reply to a coin request has at most the requested length. -/
theorem length_le_of_mem_support_coinRequest {x : List Bool} {L : ℕ} {coins : List Bool}
    (h : coins ∈ OracleComp.support (coinRequest x L)) : coins.length ≤ L :=
  (OracleComp.mem_supportWith_map_iff.mp h).elim fun _ ⟨_, heq⟩ => heq ▸ List.length_take_le _ _

include hkg hkb in
/-- Both components of a derived node key are bounded by `savedCoinBudget`. -/
theorem length_le_of_mem_support_nodeKeyO {n : ℕ} {path : List Bool} {key : List Bool × List Bool}
    (h : key ∈ OracleComp.support (nodeKeyO S T n path)) :
    let (pk, sk) := key
    pk.length ≤ savedCoinBudget ck dk cb db n ∧ sk.length ≤ savedCoinBudget ck dk cb db n := by
  obtain ⟨coins, hcoins, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
  have hbound := (hkg n coins).trans <| clock_le_savedCoinBudget ck dk cb db n <|
    (length_le_of_mem_support_coinRequest hcoins).trans (hkb n)
  exact ⟨(length_le_encProd_left ..).trans hbound, (length_le_encProd_right ..).trans hbound⟩

include hsg hsb in
/-- A derived signature is bounded by `sigBound`. -/
theorem length_le_of_mem_support_signAtO {path sk msg σ : List Bool} {u K L : ℕ}
    (hsk : sk.length ≤ K) (hu : u ≤ 1) (hmsg : msg.length ≤ L)
    (h : σ ∈ OracleComp.support (signAtO S T path sk u msg)) :
    σ.length ≤ sigBound cs ds cB dB K L := by
  obtain ⟨coins, hcoins, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
  have hlen := ((length_le_of_mem_support_coinRequest hcoins).trans (hsb sk u msg)).trans
    (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (by enc_len : _ ≤ 2 * K + L + 5) dB))
  exact (hsg sk u msg coins).trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by enc_len) ds))

end Bounds

/-- Certifying the chain to a leaf's parent is uniformly strict oracle PPT in `(n, leaf)`. -/
theorem isOraclePPTOn_certifyO (hdepth : ComputableInPolyTime depth encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary encBits) encCertState
      (fun p : ℕ × List Bool => certifyO S T depth p.1 p.2) := by
  obtain ⟨ck, dk, hkg⟩ := T.keyGenWith_polyTime.polyBounded_length.exists_le
  obtain ⟨cb, db, hkb⟩ := T.keyGenBudget_polyTime.polyBounded_length.exists_le
  obtain ⟨cs, ds, hsg⟩ := T.signWith_polyTime.polyBounded_length.exists_le
  obtain ⟨cB, dB, hsb⟩ := T.signBudget_polyTime.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate] at hkb hsb
  let K (a : (ℕ × List Bool) × List Bool × List Bool) :=
    savedCoinBudget ck dk cb db a.1.1 + a.2.1.length + a.2.2.length
  let G a := 10 * K a + 2 * sigBound cs ds cB dB (K a) (K a) + 8
  have hK : ComputableInPolyTime K
      (encProd (encProd encUnary encBits) (encProd encBits encBits)) encUnary := by realize_ppt [K]
  have hB : ComputableInPolyTime (fun a => sigBound cs ds cB dB (K a) (K a)) _ encUnary :=
    (computableInPolyTime_sigBound cs ds cB dB).comp (hK.prod hK)
  refine (isOraclePPTOn_nodeKeyO (ComputableInPolyTime.fst _ _) (.const [])).bind_with ?_
  refine (IsOraclePPTOn.iterateWith_spec (by fun_prop) (by realize_ppt)
    (by realize_ppt [certifyStepO])
    (fun a i s => s.keyPair.2.length ≤ K a ∧ (encCertState s).length ≤ (i + 1) * G a)
    (fun a => ⟨by simp only [K]; omega, by enc_len [encCertState_apply, K, G]⟩)
    (fun a i s _ ⟨hsk, hlen⟩ next hnext => ?_)
    (show ComputableInPolyTime (fun a => (depth a.1.1 + 1) * G a) _ encUnary by
      realize_ppt [G]).polyBounded fun a i _ hi ⟨_, hlen⟩ =>
      hlen.trans (Nat.mul_le_mul_right _ (by omega))).1
  supp_cases hnext [certifyStepO] with ⟨child, hchild, σ, hσ, rfl⟩
  have hK' : savedCoinBudget ck dk cb db a.1.1 ≤ K a := by simp only [K]; omega
  obtain ⟨hc1, hc2⟩ := length_le_of_mem_support_nodeKeyO (fun n c => hkg (n, c)) hkb hchild
  have hσ' := length_le_of_mem_support_signAtO (fun s u m c => hsg ((s, u, m), c))
    (fun s u m => hsb (s, u, m)) hsk (Bool.toNat_le _) (hc1.trans hK') hσ
  have hG : G a = 10 * K a + 2 * sigBound cs ds cB dB (K a) (K a) + 8 := rfl
  refine ⟨hc2.trans hK', ?_⟩
  rw [Nat.add_one_mul (i + 1)]
  enc_len [encCertState_apply, encList_append] at hlen ⊢

/-- The oracle signer is uniformly strict oracle PPT in `(n, msg)`. -/
theorem isOraclePPTOn_signO (hdepth : ComputableInPolyTime depth encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => signO S T depth p.1 p.2) := by
  have _ := isOraclePPTOn_certifyO (S := S) (T := T) hdepth
  simp only [signO, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
    ← List.getD_eq_getElem?_getD]
  realize_ppt [encodeSignature]

/-- The simulated tree game is uniformly strict oracle PPT in the unary parameter for every
oracle-PPT forger. -/
theorem isOraclePPTOn_simulateTreeGame (hdepth : ComputableInPolyTime depth encUnary encUnary)
    {adversary : Forger} (hA : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPTOn encUnary encBool (fun n => simulateTreeGame S T depth adversary n) := by
  have _ := isOraclePPTOn_signO (S := S) (T := T) hdepth
  have _ := computableInPolyTime_verify (S := S) (depth := depth) hdepth
  have _ := hA.on.run_interpret_preprocess_open_of_cons_le (External := Unit)
    (input := encProd encUnary (encProd encBits encBits)) (operationEncoding := encFinEnum Unit)
    (handler := fun c : ℕ × List Bool × List Bool => signHandler S T depth c.1)
    (prepare := fun c => (c.1, encProd encUnary encBits (c.1, c.2.1)))
    (initial := fun _ => []) (entryEncoding := encBits) (entryBound := fun _ w => w.length)
    (by fun_prop) (by realize_ppt [signHandler]) (.const []) (by growth_poly)
    fun _ request _ _ h => by
      supp_cases h [signHandler] with ⟨_, _, rfl⟩
      exact Or.inr ⟨request.2, rfl, le_rfl⟩
  realize_ppt [simulateTreeGame]

/-- The coin adversary is uniformly strict oracle PPT: the seeded algorithms' certificates supply
the polynomial bounds. -/
theorem isOraclePPT_treeCoinAdversary (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) {inv : ℕ → ℕ}
    (hinvPoly : ComputableInPolyTime inv encUnary encUnary) {adversary : Forger}
    (hA : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT encBool (treeCoinAdversary S T depth N inv adversary) := by
  have _ := isOraclePPTOn_simulateTreeGame (S := S) (T := T) hdepth hA
  exact IsOraclePPTOn.isOraclePPT (by realize_ppt [treeCoinAdversary])

end Efficiency

/-! ### Injective parameter schedule above any coin budget -/

/-- Pair `n` with `budget n + 1` to obtain an injective PRF parameter schedule satisfying
`n ≤ coinParam budget n` and `budget n < coinParam budget n`, without assuming `budget` is
monotone. -/
@[expose] def coinParam (budget : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.pair n (budget n + 1)

/-- Bounded-search left inverse of `coinParam budget`. -/
@[expose] def coinParamInv (budget : ℕ → ℕ) (M : ℕ) : ℕ :=
  Nat.findGreatest (fun k => coinParam budget k = M) M

theorem le_coinParam (budget : ℕ → ℕ) (n : ℕ) : n ≤ coinParam budget n :=
  Nat.left_le_pair n (budget n + 1)

theorem lt_coinParam (budget : ℕ → ℕ) (n : ℕ) : budget n < coinParam budget n :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self (budget n)) (Nat.right_le_pair n (budget n + 1))

theorem coinParam_injective (budget : ℕ → ℕ) : Function.Injective (coinParam budget) :=
  fun _ _ h => by simpa [coinParam] using congrArg (Prod.fst ∘ Nat.unpair) h

@[simp]
theorem coinParamInv_coinParam (budget : ℕ → ℕ) (n : ℕ) :
    coinParamInv budget (coinParam budget n) = n :=
  coinParam_injective budget <|
    Nat.findGreatest_spec (P := (coinParam budget · = _)) (le_coinParam budget n) rfl

theorem computableInPolyTime_coinParam {budget : ℕ → ℕ}
    (hbudget : ComputableInPolyTime budget encUnary encUnary) :
    ComputableInPolyTime (coinParam budget) encUnary encUnary := by
  realize_ppt [coinParam]

theorem computableInPolyTime_coinParamInv {budget : ℕ → ℕ}
    (hbudget : ComputableInPolyTime budget encUnary encUnary) :
    ComputableInPolyTime (coinParamInv budget) encUnary encUnary := by
  have _ := computableInPolyTime_coinParam hbudget
  realize_ppt [coinParamInv]

/-! ### The hybrid, with a negligible error -/

/-- **Pseudorandom coins may be replaced by random coins**: for a pseudorandom function, an
oracle-PPT forger, polynomial-time `depth`, `N` with `n ≤ N n` and a polynomial-time left
inverse `inv` of `N`, the forging probability against the tree scheme with coins `prfCoins family`
exceeds the forging probability with random coins by a negligible function. -/
theorem exists_negligible_treeGame_le {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunction family) (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) (hNge : ∀ n, n ≤ N n) {inv : ℕ → ℕ}
    (hinvPoly : ComputableInPolyTime inv encUnary encUnary) (hinv : ∀ n, inv (N n) = n)
    {adversary : Forger} (hA : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      Game.succProbability (ProbComp.eval (treeGame S T depth N (prfCoins family) adversary n)) ≤
        Game.succProbability (ProbComp.eval (treeIdealGame S T depth N adversary n)) + ε n :=
  ⟨_, (hF.coinIndistinguishable _
      (isOraclePPT_treeCoinAdversary hdepth hN hinvPoly hA)).comp_polynomiallyLowerBounded
    (.mono_of_le .id hNge), succProbability_treeGame_le family hinv adversary⟩

/-- **Pseudorandom coins at `coinParam budget`**: for any polynomial-time unary `budget`,
instantiating the PRF parameter at `coinParam budget` replaces `prfCoins family` with random
function coins up to a negligible error, with no separate left-inverse hypothesis. -/
theorem exists_negligible_treeGame_coinParam_le {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunction family) (hdepth : ComputableInPolyTime depth encUnary encUnary)
    {budget : ℕ → ℕ} (hbudget : ComputableInPolyTime budget encUnary encUnary)
    {adversary : Forger} (hA : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      Game.succProbability (ProbComp.eval
        (treeGame S T depth (coinParam budget) (prfCoins family) adversary n)) ≤
        Game.succProbability (ProbComp.eval
          (treeIdealGame S T depth (coinParam budget) adversary n)) + ε n :=
  exists_negligible_treeGame_le S T depth (coinParam budget) hF hdepth
    (computableInPolyTime_coinParam hbudget) (le_coinParam budget)
    (computableInPolyTime_coinParamInv hbudget) (coinParamInv_coinParam budget) hA

end TreeSignature

end Cslib.Crypto
