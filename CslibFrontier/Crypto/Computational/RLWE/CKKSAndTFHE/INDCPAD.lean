/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
public import CslibFrontier.Probability.StatisticalDistance.BoxSmudging
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IND-CPA^D Security Game and Noise-Flooding Simulation Lemmas for Approximate HE

Formalizes the IND-CPA^D security game for approximate homomorphic encryption introduced by
Li and Micciancio [LiMicciancio2021], proves its exact game-law equivalence with passive IND-CPA
when no decryption queries are made (`q_D = 0`), proves concrete statistical-simulation bounds
for `q_D`-decryption-query adversaries, and instantiates them with polynomial noise flooding and
paired approximate-correctness bounds on `Cslib.Crypto.RLWE.CKKS` via
`Cslib.Crypto.RLWE.ThresholdFHE.polySmudging_closeTo`:

1. **Structured IND-CPA^D game** (`KeyPair`, `ApproxHEScheme`, `INDCPADEntry`, `INDCPADState`,
   `INDCPADQuery`, `indCPADOracle`, `indCPADRealGame`, `indCPADAdvantage`): stateful left-or-right
   challenger supporting `Enc(m₀, m₁)`, `Eval(op, idxs)` (updating both `m₀`, `m₁`, and `ct`), and
   restricted `Dec(idx)` (permitted only when `m₀ = m₁`).
2. **Exact `q_D = 0` equivalence with passive IND-CPA** (`INDCPAQuery`, `indCPAOracle`,
   `indCPAGame`, `indCPAAdvantage`, `liftPassiveAdversary`, `stripDecAdversary`,
   `indCPADAdvantage_liftPassiveAdversary`, `indCPADRealGame_eq_passive_of_decQueryBounded_zero`):
   when `q_D = 0`, the real `IND-CPA^D` game law coincides identically with the passive `IND-CPA`
   game law of `stripDecAdversary A`.
3. **Smudging / noise-flooding statistical-simulation lemmas** (`indCPADSimGame`,
   `indCPADSimAdvantage`, `indCPADSimGuessGame`, `toPassiveAdversary`,
   `indCPADSimGame_eq_indCPAGame_toPassiveAdversary`, `indCPADSimGuessGame_eq_indCPAGuessGame`,
   `closeTo_indCPADRealGame_indCPADSimGame`, `indCPADAdvantage_le_sim_add_two_mul`,
   `indCPADGuessAdvantage_le_sim_add_mul`): when every valid decryption output lies within
   statistical distance `δ` (`CloseTo`) of a plaintext-only simulator `sim`, any
   `q_D`-decryption-query adversary has two-world `IND-CPA^D` advantage at most
   `indCPADSimAdvantage + 2 * q_D * δ` (and single-world random-bit guessing advantage at most
   `Game.guessingAdvantage (indCPADSimGuessGame ...) + q_D * δ`), while `indCPADSimGame` equals the
   passive `IND-CPA` game law of `toPassiveAdversary` whenever `sim` is given by a `ProbComp`
   sampler.
4. **CKKS noise-flooding instantiation and approximate correctness** (`BoundedPoly`,
   `ckksFloodedDecComp`, `ckksIdealDecComp`, `ckksFloodedDecComp_coeff_error_le`,
   `ckksFloodedDecComp_decode_error_le`, `closeTo_ckksFloodedDec_ideal`, `ckksFloodedFreshScheme`,
   `ckksFloodedFreshScheme_dec_error_le`, `indCPADAdvantage_ckksFloodedFreshScheme_le`): adding
   uniform box smudging noise of radius `B_sm` yields a concrete statistical-simulation bound
   `2 * q_D * (d * B_e / (2 * B_sm + 1))` on fresh encryptions (`Op = Empty`), paired with
   coefficientwise (`≤ B_e + B_sm`) and complex-slot `CKKS.decode` (`≤ d * (B_e + B_sm) / Δ`)
   approximate-correctness bounds.

## Scope

* `[LiMicciancio2021]` and `[CheonKimKimSong2017]` are cited as literature references; primary
  paper PDFs were not locally inspected for internal theorem or page locators.
* `indCPADAdvantage_le_sim_add_two_mul` and `indCPADGuessAdvantage_le_sim_add_mul` support
  arbitrary homomorphic operation sets `Op`; the concrete CKKS instantiation
  `ckksFloodedFreshScheme` is symmetric-key (`PK = Unit`), covers fresh encryptions only
  (`Op = Empty`), and outputs un-decoded integer polynomials `Negacyclic ℤ d` (connected to
  complex-slot `CKKS.decode` via `ckksFloodedDecComp_decode_error_le` and
  `ckksFloodedFreshScheme_dec_error_le`).
* `indCPADAdvantage_le_sim_add_two_mul`, `indCPADGuessAdvantage_le_sim_add_mul`, and
  `indCPADAdvantage_ckksFloodedFreshScheme_le` are concrete statistical-simulation lemmas
  (`Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ`), not end-to-end computational `IND-CPA^D` security
  theorems: `INDCPADAdversary` is an unbounded `ProbOracleComp` adversary, `toPassiveAdversary`
  has no `IsOraclePPT` efficiency witness or `Enc`/`Eval` query-count preservation theorem here,
  `ckksIdealDecComp` samples via odd-modulus `sampleBox`, and no composition with a multi-query
  RLWE / Module-LWE passive `IND-CPA` theorem is proved here.

## Main definitions

* `Cslib.Crypto.RLWE.CKKSAndTFHE.KeyPair`, `Cslib.Crypto.RLWE.CKKSAndTFHE.ApproxHEScheme`:
  structured key pair and approximate homomorphic encryption scheme record.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.INDCPADQuery`, `Cslib.Crypto.RLWE.CKKSAndTFHE.INDCPADState`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADRealGame`, `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADSimGame`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADSimAdvantage`:
  stateful IND-CPA^D real and simulated oracles, games, and two-world advantages.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.INDCPAQuery`, `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPAGame`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPAAdvantage`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.toPassiveAdversary`: passive IND-CPA game and reduction compiler.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.ckksFloodedDecComp`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.ckksFloodedFreshScheme`: noise-flooded CKKS decryption and scheme.

## Main results

* `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_liftPassiveAdversary`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADRealGame_eq_passive_of_decQueryBounded_zero`: exact
  game-law equivalence with passive IND-CPA at `q_D = 0`.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADSimGame_eq_indCPAGame_toPassiveAdversary`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADSimGuessGame_eq_indCPAGuessGame`: exact game-law
  equivalence between simulated IND-CPA^D and passive IND-CPA.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.closeTo_indCPADRealGame_indCPADSimGame`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_le_sim_add_two_mul`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADGuessAdvantage_le_sim_add_mul`: concrete smudging /
  noise-flooding statistical-simulation lemmas.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.ckksFloodedDecComp_coeff_error_le`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.ckksFloodedDecComp_decode_error_le`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.ckksFloodedFreshScheme_dec_error_le`: paired approximate
  correctness bounds for noise-flooded CKKS decryption.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.indCPADAdvantage_ckksFloodedFreshScheme_le`: concrete CKKS
  noise-flooding statistical-simulation lemma on fresh symmetric-key encryptions.

## References

* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
-/

public section

namespace Cslib.Crypto.RLWE.CKKSAndTFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS
open Cslib.Crypto.RLWE.ThresholdFHE Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Approximate HE Schemes and the IND-CPA^D Oracle -/

/-- Key pair `(pk, sk)` produced by an approximate homomorphic encryption scheme. -/
@[ext]
structure KeyPair (PK SK : Type) where
  /-- Public or evaluation key visible to the adversary. -/
  pk : PK
  /-- Secret decryption key held by the challenger. -/
  sk : SK

/-- Approximate homomorphic encryption scheme with possibly randomized decryption `dec`. -/
structure ApproxHEScheme (M Ct PK SK Op Out : Type) where
  /-- Key-generation distribution producing `(pk, sk)`. -/
  keyGen : PMF (KeyPair PK SK)
  /-- Probabilistic encryption of a plaintext under `(pk, sk)`. -/
  enc : PK → SK → M → PMF Ct
  /-- Plaintext semantics of a homomorphic operation on a list of plaintexts. -/
  evalPlain : Op → List M → M
  /-- Homomorphic ciphertext evaluation under `pk`. -/
  evalCt : PK → Op → List Ct → Ct
  /-- Approximate (possibly noise-flooded) decryption returning a distribution over `Out`. -/
  dec : SK → Ct → PMF Out

private structure PlaintextPair (M : Type) where
  msg0 : M
  msg1 : M

/-- One recorded entry in the IND-CPA^D state table `(m₀, m₁, ct)`. -/
@[ext]
structure INDCPADEntry (M Ct : Type) where
  /-- Left-world plaintext `m₀`. -/
  msg0 : M
  /-- Right-world plaintext `m₁`. -/
  msg1 : M
  /-- Ciphertext corresponding to `m_b` under the challenge bit `b`. -/
  ct : Ct

private def INDCPADEntry.toPlaintextPair {M Ct : Type} (e : INDCPADEntry M Ct) :
    PlaintextPair M :=
  ⟨e.msg0, e.msg1⟩

private theorem INDCPADEntry.toPlaintextPair_msg0 {M Ct : Type} (e : INDCPADEntry M Ct) :
    e.toPlaintextPair.msg0 = e.msg0 := rfl

private theorem INDCPADEntry.toPlaintextPair_msg1 {M Ct : Type} (e : INDCPADEntry M Ct) :
    e.toPlaintextPair.msg1 = e.msg1 := rfl

/-- Stateful table maintained by the IND-CPA^D oracle. -/
@[ext]
structure INDCPADState (M Ct : Type) where
  /-- Recorded `(m₀, m₁, ct)` triples in insertion order. -/
  entries : List (INDCPADEntry M Ct)

/-- Stateful ciphertext table maintained by the passive IND-CPA oracle. -/
@[ext]
structure INDCPAState (Ct : Type) where
  /-- Recorded ciphertexts in insertion order. -/
  cts : List Ct

/-- Queries exposed by the IND-CPA^D challenger: left-right encryption, homomorphic evaluation,
and restricted decryption. -/
inductive INDCPADQuery (M Op : Type) : Type
  /-- Left-right encryption query `Enc(m₀, m₁)`. -/
  | enc (m₀ m₁ : M) : INDCPADQuery M Op
  /-- Homomorphic evaluation query `Eval(op, idxs)`. -/
  | eval (op : Op) (idxs : List ℕ) : INDCPADQuery M Op
  /-- Restricted decryption query `Dec(idx)`, permitted only when `m₀ = m₁`. -/
  | dec (idx : ℕ) : INDCPADQuery M Op

/-- Queries exposed by the passive IND-CPA challenger (encryption and evaluation only). -/
inductive INDCPAQuery (M Op : Type) : Type
  /-- Left-right encryption query `Enc(m₀, m₁)`. -/
  | enc (m₀ m₁ : M) : INDCPAQuery M Op
  /-- Homomorphic evaluation query `Eval(op, idxs)`. -/
  | eval (op : Op) (idxs : List ℕ) : INDCPAQuery M Op

/-- Oracle reply specification for `INDCPADQuery`. -/
abbrev indCPADSpec (M Ct Op Out : Type) : INDCPADQuery M Op → Type
  | .enc _ _ => Ct
  | .eval _ _ => Option Ct
  | .dec _ => Option Out

/-- Oracle reply specification for passive `INDCPAQuery`. -/
abbrev indCPASpec (M Ct Op : Type) : INDCPAQuery M Op → Type
  | .enc _ _ => Ct
  | .eval _ _ => Option Ct

/-- Query cost assigning `1` to each `Dec` query and `0` to `Enc` and `Eval` queries. -/
@[expose] def decQueryCost {M Op : Type} : INDCPADQuery M Op → ℕ
  | .enc _ _ => 0
  | .eval _ _ => 0
  | .dec _ => 1

@[simp, scoped grind =]
theorem decQueryCost_enc {M Op : Type} (m₀ m₁ : M) :
    decQueryCost (Op := Op) (.enc m₀ m₁) = 0 := rfl

@[simp, scoped grind =]
theorem decQueryCost_eval {M Op : Type} (op : Op) (idxs : List ℕ) :
    decQueryCost (M := M) (.eval op idxs) = 0 := rfl

@[simp, scoped grind =]
theorem decQueryCost_dec {M Op : Type} (idx : ℕ) :
    decQueryCost (M := M) (Op := Op) (.dec idx) = 1 := rfl

/-- An adaptive IND-CPA^D adversary given `pk` with access to `(Enc, Eval, Dec)`. -/
abbrev INDCPADAdversary (M Ct PK Op Out : Type) :=
  PK → ProbOracleComp (indCPADSpec M Ct Op Out) Bool

/-- An adaptive passive IND-CPA adversary given `pk` with access to `(Enc, Eval)`. -/
abbrev INDCPAAdversary (M Ct PK Op : Type) :=
  PK → ProbOracleComp (indCPASpec M Ct Op) Bool

/-- `A` makes at most `q_D` decryption queries on every execution path (with unbounded `Enc`,
`Eval`, and private sampling calls). -/
@[expose] def DecQueryBounded {M Ct PK Op Out : Type}
    (A : INDCPADAdversary M Ct PK Op Out) (q_D : ℕ) : Prop :=
  ∀ pk, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost) (A pk) q_D

/-- Stateful real IND-CPA^D challenger oracle for challenge bit `b`. -/
@[expose] noncomputable def indCPADOracle {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (pk : PK) (sk : SK) (b : Bool) :
    (q : INDCPADQuery M Op) → StateT (INDCPADState M Ct) PMF (indCPADSpec M Ct Op Out q)
  | .enc m₀ m₁, st =>
      (scheme.enc pk sk (if b then m₁ else m₀)).map fun ct =>
        (ct, ⟨st.entries ++ [⟨m₀, m₁, ct⟩]⟩)
  | .eval op idxs, st =>
      match idxs.mapM (fun i => st.entries[i]?) with
      | some es =>
          let m₀ := scheme.evalPlain op (es.map INDCPADEntry.msg0)
          let m₁ := scheme.evalPlain op (es.map INDCPADEntry.msg1)
          let ct := scheme.evalCt pk op (es.map INDCPADEntry.ct)
          PMF.pure (some ct, ⟨st.entries ++ [⟨m₀, m₁, ct⟩]⟩)
      | none => PMF.pure (none, st)
  | .dec idx, st =>
      match st.entries[idx]? with
      | some e =>
          if e.msg0 = e.msg1 then
            (scheme.dec sk e.ct).map fun y => (some y, st)
          else
            PMF.pure (none, st)
      | none => PMF.pure (none, st)

/-- Stateful simulated-decryption IND-CPA^D oracle answering valid `Dec` queries via a
plaintext-only simulator `sim : PK → M → PMF Out` independent of `sk` and `ct`. -/
@[expose] noncomputable def indCPADSimOracle {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (sim : PK → M → PMF Out)
    (pk : PK) (sk : SK) (b : Bool) :
    (q : INDCPADQuery M Op) → StateT (INDCPADState M Ct) PMF (indCPADSpec M Ct Op Out q)
  | .enc m₀ m₁, st =>
      (scheme.enc pk sk (if b then m₁ else m₀)).map fun ct =>
        (ct, ⟨st.entries ++ [⟨m₀, m₁, ct⟩]⟩)
  | .eval op idxs, st =>
      match idxs.mapM (fun i => st.entries[i]?) with
      | some es =>
          let m₀ := scheme.evalPlain op (es.map INDCPADEntry.msg0)
          let m₁ := scheme.evalPlain op (es.map INDCPADEntry.msg1)
          let ct := scheme.evalCt pk op (es.map INDCPADEntry.ct)
          PMF.pure (some ct, ⟨st.entries ++ [⟨m₀, m₁, ct⟩]⟩)
      | none => PMF.pure (none, st)
  | .dec idx, st =>
      match st.entries[idx]? with
      | some e =>
          if e.msg0 = e.msg1 then
            (sim pk e.msg0).map fun y => (some y, st)
          else
            PMF.pure (none, st)
      | none => PMF.pure (none, st)

/-- Stateful passive IND-CPA challenger oracle (supporting `Enc` and `Eval` only). -/
@[expose] noncomputable def indCPAOracle {M Ct PK SK Op Out : Type}
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (pk : PK) (sk : SK) (b : Bool) :
    (q : INDCPAQuery M Op) → StateT (INDCPAState Ct) PMF (indCPASpec M Ct Op q)
  | .enc m₀ m₁, st =>
      (scheme.enc pk sk (if b then m₁ else m₀)).map fun ct => (ct, ⟨st.cts ++ [ct]⟩)
  | .eval op idxs, st =>
      match idxs.mapM (fun i => st.cts[i]?) with
      | some cs =>
          let ct := scheme.evalCt pk op cs
          PMF.pure (some ct, ⟨st.cts ++ [ct]⟩)
      | none => PMF.pure (none, st)

/-- Real IND-CPA^D experiment for challenge bit `b`. -/
@[expose] noncomputable def indCPADRealGame {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (b : Bool)
    (A : INDCPADAdversary M Ct PK Op Out) : Game :=
  scheme.keyGen.bind fun kp =>
    (ProbOracleComp.runWith (indCPADOracle scheme kp.pk kp.sk b) (A kp.pk) ⟨[]⟩).map Prod.fst

/-- Simulated-decryption IND-CPA^D experiment for challenge bit `b`. -/
@[expose] noncomputable def indCPADSimGame {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (sim : PK → M → PMF Out) (b : Bool)
    (A : INDCPADAdversary M Ct PK Op Out) : Game :=
  scheme.keyGen.bind fun kp =>
    (ProbOracleComp.runWith (indCPADSimOracle scheme sim kp.pk kp.sk b) (A kp.pk) ⟨[]⟩).map Prod.fst

/-- Passive IND-CPA experiment for challenge bit `b`. -/
@[expose] noncomputable def indCPAGame {M Ct PK SK Op Out : Type}
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (b : Bool)
    (A : INDCPAAdversary M Ct PK Op) : Game :=
  scheme.keyGen.bind fun kp =>
    (ProbOracleComp.runWith (indCPAOracle scheme kp.pk kp.sk b) (A kp.pk) ⟨[]⟩).map Prod.fst

/-- Two-world IND-CPA^D distinguishing advantage of `A`. -/
@[expose] noncomputable def indCPADAdvantage {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (A : INDCPADAdversary M Ct PK Op Out) : ℝ≥0 :=
  Game.advantage (indCPADRealGame scheme false A) (indCPADRealGame scheme true A)

/-- Two-world simulated-decryption IND-CPA^D distinguishing advantage of `A`. -/
@[expose] noncomputable def indCPADSimAdvantage {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (sim : PK → M → PMF Out)
    (A : INDCPADAdversary M Ct PK Op Out) : ℝ≥0 :=
  Game.advantage (indCPADSimGame scheme sim false A) (indCPADSimGame scheme sim true A)

/-- Two-world passive IND-CPA distinguishing advantage of `A`. -/
@[expose] noncomputable def indCPAAdvantage {M Ct PK SK Op Out : Type}
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (A : INDCPAAdversary M Ct PK Op) : ℝ≥0 :=
  Game.advantage (indCPAGame scheme false A) (indCPAGame scheme true A)

/-- Single-world random-bit IND-CPA^D guessing game (`b ← Uniform(Bool)`, win iff `b' = b`). -/
@[expose] noncomputable def indCPADGuessGame {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (A : INDCPADAdversary M Ct PK Op Out) : Game := do
  let b ← PMF.uniformOfFintype Bool
  let guess ← indCPADRealGame scheme b A
  return decide (guess = b)

/-- Single-world random-bit simulated-decryption IND-CPA^D guessing game (`b ← Uniform(Bool)`,
win iff `b' = b`). -/
@[expose] noncomputable def indCPADSimGuessGame {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (sim : PK → M → PMF Out)
    (A : INDCPADAdversary M Ct PK Op Out) : Game := do
  let b ← PMF.uniformOfFintype Bool
  let guess ← indCPADSimGame scheme sim b A
  return decide (guess = b)

/-- Single-world random-bit passive IND-CPA guessing game (`b ← Uniform(Bool)`, win iff
`b' = b`). -/
@[expose] noncomputable def indCPAGuessGame {M Ct PK SK Op Out : Type}
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (A : INDCPAAdversary M Ct PK Op) : Game := do
  let b ← PMF.uniformOfFintype Bool
  let guess ← indCPAGame scheme b A
  return decide (guess = b)

/-! ### 2. Exact `q_D = 0` Reduction to Passive IND-CPA -/

private theorem mapM_getElem?_map {α β : Type} (f : α → β) (xs : List α) (idxs : List ℕ) :
    idxs.mapM (fun i => (xs.map f)[i]?) = (idxs.mapM (fun i => xs[i]?)).map (List.map f) := by
  induction idxs with
  | nil => rfl
  | cons i tl ih =>
    simp only [List.mapM_cons]
    rw [List.getElem?_map, ih]
    cases xs[i]? with
    | none => rfl
    | some x =>
      cases tl.mapM (fun j => xs[j]?) <;> rfl

/-- Embed a passive `INDCPAAdversary` into `INDCPADAdversary` making zero decryption queries. -/
@[expose] def liftPassiveAdversary {M Ct PK Op Out : Type}
    (B : INDCPAAdversary M Ct PK Op) : INDCPADAdversary M Ct PK Op Out :=
  fun pk =>
    ProbOracleComp.simulate
      (fun q => match q with
        | .enc m₀ m₁ => ProbOracleComp.query (INDCPADQuery.enc m₀ m₁)
        | .eval op idxs => ProbOracleComp.query (INDCPADQuery.eval op idxs))
      (B pk)

/-- A lifted passive adversary makes zero decryption queries (`q_D = 0`). -/
theorem decQueryBounded_liftPassiveAdversary {M Ct PK Op Out : Type}
    (B : INDCPAAdversary M Ct PK Op) :
    DecQueryBounded (Out := Out) (liftPassiveAdversary B) 0 := by
  intro pk
  let prog : ProbOracleComp (indCPASpec M Ct Op) Bool := B pk
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost)
    (ProbOracleComp.simulate _ prog) 0
  induction prog using ProbOracleComp.induction with
  | pure a => exact OracleComp.IsCostBounded.pure a 0
  | sample_bind n cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    simpa only [Nat.zero_add] using
      (ProbOracleComp.isCostBounded_sample decQueryCost (ProbComp.unifFin n)).bind ih
  | query_bind q cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    cases q with
    | enc m₀ m₁ =>
      simpa only [decQueryCost_enc, Nat.zero_add] using
        (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc m₀ m₁)).bind ih
    | eval op idxs =>
      simpa only [decQueryCost_eval, Nat.zero_add] using
        (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.eval op idxs)).bind ih

/-- Running a lifted passive adversary in the real IND-CPA^D game produces the exact same output
distribution as running it in the passive IND-CPA game. -/
theorem indCPADRealGame_liftPassiveAdversary {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (b : Bool) (B : INDCPAAdversary M Ct PK Op) :
    indCPADRealGame scheme b (liftPassiveAdversary B) = indCPAGame scheme b B := by
  unfold indCPADRealGame indCPAGame liftPassiveAdversary
  refine congrArg (PMF.bind scheme.keyGen) (funext fun kp => ?_)
  rw [ProbOracleComp.runWith_simulate_eta]
  have hmap := ProbOracleComp.runWith_map_state
    (oracle := fun q st =>
      ProbOracleComp.runWith (indCPADOracle scheme kp.pk kp.sk b)
        (match q with
          | .enc m₀ m₁ => ProbOracleComp.query (INDCPADQuery.enc m₀ m₁)
          | .eval op idxs => ProbOracleComp.query (INDCPADQuery.eval op idxs)) st)
    (oracle' := indCPAOracle scheme kp.pk kp.sk b)
    (represent := fun st : INDCPADState M Ct => (⟨st.entries.map INDCPADEntry.ct⟩ : INDCPAState Ct))
    (fun q st => by
      cases q with
      | enc m₀ m₁ =>
        simp only [ProbOracleComp.runWith_query, indCPADOracle, indCPAOracle, PMF.map_comp,
          Function.comp_def, List.map_append, List.map_cons, List.map_nil]
      | eval op idxs =>
        simp only [ProbOracleComp.runWith_query, indCPADOracle, indCPAOracle,
          mapM_getElem?_map INDCPADEntry.ct st.entries idxs]
        cases h : idxs.mapM (fun i => st.entries[i]?) with
        | none => simp
        | some es => simp [List.map_append])
    (B kp.pk) ⟨[]⟩
  have hfst := congrArg (PMF.map Prod.fst) hmap
  simpa only [PMF.map_comp, Function.comp_def, List.map_nil] using hfst

/-- Lifting a passive adversary into IND-CPA^D preserves its exact distinguishing advantage. -/
theorem indCPADAdvantage_liftPassiveAdversary {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (B : INDCPAAdversary M Ct PK Op) :
    indCPADAdvantage scheme (liftPassiveAdversary B) = indCPAAdvantage scheme B := by
  simp only [indCPADAdvantage, indCPAAdvantage, indCPADRealGame_liftPassiveAdversary]

/-- Convert any `0`-decryption-query IND-CPA^D adversary into a passive `INDCPAAdversary`. -/
@[expose] def stripDecAdversary {M Ct PK Op Out : Type}
    (A : INDCPADAdversary M Ct PK Op Out) : INDCPAAdversary M Ct PK Op :=
  fun pk =>
    ProbOracleComp.simulate
      (fun q => match q with
        | .enc m₀ m₁ => ProbOracleComp.query (INDCPAQuery.enc m₀ m₁)
        | .eval op idxs => ProbOracleComp.query (INDCPAQuery.eval op idxs)
        | .dec _ => pure none)
      (A pk)

private theorem runWith_eq_stripDec_of_cost_zero {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (pk : PK) (sk : SK) (b : Bool)
    (prog : ProbOracleComp (indCPADSpec M Ct Op Out) Bool) {n : ℕ}
    (hprog : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost) prog n)
    (hn : n = 0) (st : INDCPADState M Ct) :
    (ProbOracleComp.runWith (indCPADOracle scheme pk sk b) prog st).map Prod.fst =
      (ProbOracleComp.runWith (indCPAOracle scheme pk sk b)
        (ProbOracleComp.simulate
          (fun q => match q with
            | .enc m₀ m₁ => ProbOracleComp.query (INDCPAQuery.enc m₀ m₁)
            | .eval op idxs => ProbOracleComp.query (INDCPAQuery.eval op idxs)
            | .dec _ => pure none)
          prog)
        ⟨st.entries.map INDCPADEntry.ct⟩).map Prod.fst := by
  induction hprog generalizing st with
  | pure a => simp [runWith_norm, pmf_norm]
  | liftBind q cont m hq ih =>
    have hqz : Sum.elim (fun _ => 0) decQueryCost q = 0 := by omega
    have hm : m = 0 := by omega
    cases q with
    | inl k =>
      change (ProbOracleComp.runWith (indCPADOracle scheme pk sk b)
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) st).map Prod.fst =
        (ProbOracleComp.runWith (indCPAOracle scheme pk sk b)
          (ProbOracleComp.simulate _
            (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont))
          ⟨st.entries.map INDCPADEntry.ct⟩).map Prod.fst
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun r => ih r hm st)
    | inr q =>
      change (ProbOracleComp.runWith (indCPADOracle scheme pk sk b)
          (ProbOracleComp.query q >>= cont) st).map Prod.fst =
        (ProbOracleComp.runWith (indCPAOracle scheme pk sk b)
          (ProbOracleComp.simulate _
            (ProbOracleComp.query (spec := indCPADSpec M Ct Op Out) q >>= cont))
          ⟨st.entries.map INDCPADEntry.ct⟩).map Prod.fst
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      cases q with
      | enc m₀ m₁ =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          indCPADOracle, indCPAOracle, pmf_norm, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun ct => ?_)
        have hih := ih ct hm ⟨st.entries ++ [⟨m₀, m₁, ct⟩]⟩
        simpa only [List.map_append, List.map_cons, List.map_nil] using hih
      | eval op idxs =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          indCPADOracle, indCPAOracle, mapM_getElem?_map INDCPADEntry.ct st.entries idxs, pmf_norm]
        cases h : idxs.mapM (fun i => st.entries[i]?) with
        | none => simpa only [Option.map_none, PMF.pure_bind] using ih none hm st
        | some es =>
          have hih := ih (some (scheme.evalCt pk op (es.map INDCPADEntry.ct))) hm
            ⟨st.entries ++ [⟨scheme.evalPlain op (es.map INDCPADEntry.msg0),
              scheme.evalPlain op (es.map INDCPADEntry.msg1),
              scheme.evalCt pk op (es.map INDCPADEntry.ct)⟩]⟩
          simpa only [Option.map_some, PMF.pure_bind, PMF.map_bind, List.map_append, List.map_cons,
            List.map_nil] using hih
      | dec idx => simp [decQueryCost] at hqz

/-- Any `0`-decryption-query IND-CPA^D adversary has the exact same output distribution in the real
IND-CPA^D game as `stripDecAdversary A` in the passive IND-CPA game. -/
theorem indCPADRealGame_eq_passive_of_decQueryBounded_zero {M Ct PK SK Op Out : Type}
    [DecidableEq M] (scheme : ApproxHEScheme M Ct PK SK Op Out) (b : Bool)
    (A : INDCPADAdversary M Ct PK Op Out) (h0 : DecQueryBounded A 0) :
    indCPADRealGame scheme b A = indCPAGame scheme b (stripDecAdversary A) := by
  unfold indCPADRealGame indCPAGame stripDecAdversary
  refine congrArg (PMF.bind scheme.keyGen) (funext fun kp => ?_)
  simpa only [List.map_nil] using
    runWith_eq_stripDec_of_cost_zero scheme kp.pk kp.sk b (A kp.pk) (h0 kp.pk) rfl ⟨[]⟩

/-! ### 3. Smudging / Noise-Flooding Statistical-Simulation Lemmas -/

private def simDecHandler {M Ct PK Op Out : Type} [DecidableEq M]
    (evalPlain : Op → List M → M) (simComp : PK → M → ProbComp Out) (pk : PK) :
    (q : INDCPADQuery M Op) →
      StateT (List (PlaintextPair M)) (ProbOracleComp (indCPASpec M Ct Op))
        (indCPADSpec M Ct Op Out q)
  | .enc m₀ m₁, st => do
      let ct ← ProbOracleComp.query (INDCPAQuery.enc m₀ m₁)
      return (ct, st ++ [⟨m₀, m₁⟩])
  | .eval op idxs, st => do
      let ctOpt ← ProbOracleComp.query (INDCPAQuery.eval op idxs)
      match idxs.mapM (fun i => st[i]?) with
      | some ps =>
          let m₀ := evalPlain op (ps.map PlaintextPair.msg0)
          let m₁ := evalPlain op (ps.map PlaintextPair.msg1)
          return (ctOpt, st ++ [⟨m₀, m₁⟩])
      | none => return (ctOpt, st)
  | .dec idx, st =>
      match st[idx]? with
      | some p =>
          if p.msg0 = p.msg1 then do
            let y ← ProbOracleComp.sample (simComp pk p.msg0)
            return (some y, st)
          else
            return (none, st)
      | none => return (none, st)

/-- Compile an IND-CPA^D adversary `A` and plaintext-only `ProbComp` decryption simulator `simComp`
into an explicit passive `INDCPAAdversary` making zero decryption queries. -/
def toPassiveAdversary {M Ct PK Op Out : Type} [DecidableEq M]
    (evalPlain : Op → List M → M) (simComp : PK → M → ProbComp Out)
    (A : INDCPADAdversary M Ct PK Op Out) : INDCPAAdversary M Ct PK Op :=
  fun pk =>
    Prod.fst <$>
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (simDecHandler evalPlain simComp pk))
        (A pk)).run [])

private theorem simDecHandler_step {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (simComp : PK → M → ProbComp Out)
    (pk : PK) (sk : SK) (b : Bool) (q : INDCPADQuery M Op) (st : INDCPADState M Ct) :
    (indCPADSimOracle scheme (fun p m => ProbComp.eval (simComp p m)) pk sk b q st).map
        (fun (a, s') => (a, s'.entries.map INDCPADEntry.toPlaintextPair,
          (⟨s'.entries.map INDCPADEntry.ct⟩ : INDCPAState Ct))) =
      (ProbOracleComp.runWith (indCPAOracle scheme pk sk b)
        ((simDecHandler scheme.evalPlain simComp pk q).run
          (st.entries.map INDCPADEntry.toPlaintextPair))
        ⟨st.entries.map INDCPADEntry.ct⟩).map
          fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂) := by
  cases q with
  | enc m₀ m₁ =>
    simp only [indCPADSimOracle, simDecHandler, indCPAOracle, StateT.run, runWith_norm,
      pmf_norm, Function.comp_def, List.map_append, List.map_cons, List.map_nil,
      INDCPADEntry.toPlaintextPair, PMF.map]
  | eval op idxs =>
    simp only [indCPADSimOracle, simDecHandler, StateT.run, runWith_norm, indCPAOracle,
      mapM_getElem?_map INDCPADEntry.ct st.entries idxs,
      mapM_getElem?_map INDCPADEntry.toPlaintextPair st.entries idxs]
    cases h : idxs.mapM (fun i => st.entries[i]?) with
    | none => simp [runWith_norm, pmf_norm]
    | some es =>
      simp only [Option.map_some, runWith_norm, pmf_norm, List.map_map, List.map_append,
        List.map_cons, List.map_nil, INDCPADEntry.toPlaintextPair]
  | dec idx =>
    simp only [indCPADSimOracle, simDecHandler, StateT.run, List.getElem?_map]
    cases h : st.entries[idx]? with
    | none => simp [runWith_norm, pmf_norm]
    | some e =>
      simp only [Option.map_some, INDCPADEntry.toPlaintextPair_msg0,
        INDCPADEntry.toPlaintextPair_msg1]
      by_cases heq : e.msg0 = e.msg1
      · simp only [heq, ↓reduceIte, runWith_norm, pmf_norm, Function.comp_def, PMF.map]
      · simp only [heq, ↓reduceIte, runWith_norm, pmf_norm]

/-- The simulated-decryption game with a `ProbComp` plaintext-only simulator `simComp` equals
running the compiled passive adversary `toPassiveAdversary` in the passive IND-CPA game. -/
theorem indCPADSimGame_eq_indCPAGame_toPassiveAdversary {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (simComp : PK → M → ProbComp Out) (b : Bool)
    (A : INDCPADAdversary M Ct PK Op Out) :
    indCPADSimGame scheme (fun pk m => ProbComp.eval (simComp pk m)) b A =
      indCPAGame scheme b (toPassiveAdversary scheme.evalPlain simComp A) := by
  unfold indCPADSimGame indCPAGame toPassiveAdversary
  refine congrArg (PMF.bind scheme.keyGen) (funext fun kp => ?_)
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret, PMF.map_comp,
    Function.comp_def]
  have hmap := ProbOracleComp.runWith_map_state
    (oracle := indCPADSimOracle scheme (fun pk m => ProbComp.eval (simComp pk m)) kp.pk kp.sk b)
    (oracle' := fun q state =>
      (ProbOracleComp.runWith (indCPAOracle scheme kp.pk kp.sk b)
        ((simDecHandler scheme.evalPlain simComp kp.pk q).run state.1) state.2).map
        fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
    (represent := fun s : INDCPADState M Ct =>
      (s.entries.map INDCPADEntry.toPlaintextPair,
        (⟨s.entries.map INDCPADEntry.ct⟩ : INDCPAState Ct)))
    (simDecHandler_step scheme simComp kp.pk kp.sk b) (A kp.pk) ⟨[]⟩
  have hfst := congrArg (PMF.map Prod.fst) hmap
  simpa only [List.map_nil, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq] using hfst

/-- The simulated-decryption guessing game with a `ProbComp` plaintext-only simulator `simComp`
equals the passive IND-CPA guessing game for `toPassiveAdversary`. -/
theorem indCPADSimGuessGame_eq_indCPAGuessGame {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (simComp : PK → M → ProbComp Out)
    (A : INDCPADAdversary M Ct PK Op Out) :
    indCPADSimGuessGame scheme (fun pk m => ProbComp.eval (simComp pk m)) A =
      indCPAGuessGame scheme (toPassiveAdversary scheme.evalPlain simComp A) := by
  unfold indCPADSimGuessGame indCPAGuessGame
  refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun b => ?_)
  rw [indCPADSimGame_eq_indCPAGame_toPassiveAdversary]

/-- State invariant contract for IND-CPA^D smudging restoration: holds on the empty table, is
preserved by `Enc` and `Eval`, and bounds every valid (`m₀ = m₁`) decryption query within `δ` of
the plaintext-only simulator `sim`. -/
structure INDCPADSmudgingContract {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (sim : PK → M → PMF Out)
    (Inv : PK → SK → Bool → INDCPADState M Ct → Prop) (δ : ℝ≥0∞) : Prop where
  /-- The invariant holds on the empty initial table for every supported key pair. -/
  init : ∀ b, ∀ kp ∈ scheme.keyGen.support, Inv kp.pk kp.sk b ⟨[]⟩
  /-- `Enc` preserves the invariant for every supported ciphertext. -/
  enc : ∀ b, ∀ kp ∈ scheme.keyGen.support, ∀ (st : INDCPADState M Ct) (m₀ m₁ : M) (ct : Ct),
    Inv kp.pk kp.sk b st → ct ∈ (scheme.enc kp.pk kp.sk (if b then m₁ else m₀)).support →
    Inv kp.pk kp.sk b ⟨st.entries ++ [⟨m₀, m₁, ct⟩]⟩
  /-- `Eval` preserves the invariant whenever all referenced indices exist. -/
  eval : ∀ b, ∀ kp ∈ scheme.keyGen.support, ∀ (st : INDCPADState M Ct) (op : Op)
    (idxs : List ℕ) (es : List (INDCPADEntry M Ct)),
    Inv kp.pk kp.sk b st → idxs.mapM (fun i => st.entries[i]?) = some es →
    Inv kp.pk kp.sk b ⟨st.entries ++ [⟨scheme.evalPlain op (es.map INDCPADEntry.msg0),
      scheme.evalPlain op (es.map INDCPADEntry.msg1),
      scheme.evalCt kp.pk op (es.map INDCPADEntry.ct)⟩]⟩
  /-- On every invariant state, valid decryption (`msg0 = msg1`) is `δ`-close to `sim`. -/
  dec : ∀ b, ∀ kp ∈ scheme.keyGen.support, ∀ (st : INDCPADState M Ct) (idx : ℕ)
    (e : INDCPADEntry M Ct), Inv kp.pk kp.sk b st → st.entries[idx]? = some e →
    e.msg0 = e.msg1 → CloseTo (scheme.dec kp.sk e.ct) (sim kp.pk e.msg0) δ

private theorem indCPADOracle_preserve_inv {M Ct PK SK Op Out : Type} [DecidableEq M]
    {scheme : ApproxHEScheme M Ct PK SK Op Out} {sim : PK → M → PMF Out}
    {Inv : PK → SK → Bool → INDCPADState M Ct → Prop} {δ : ℝ≥0∞}
    (hc : INDCPADSmudgingContract scheme sim Inv δ) (b : Bool)
    {kp : KeyPair PK SK} (hkp : kp ∈ scheme.keyGen.support)
    (q : ℕ ⊕ INDCPADQuery M Op) (st : INDCPADState M Ct) (hst : Inv kp.pk kp.sk b st)
    (a : probOracleSpec (indCPADSpec M Ct Op Out) q) (st' : INDCPADState M Ct)
    (hm : (a, st') ∈ (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
      (indCPADOracle scheme kp.pk kp.sk b) q st).support) : Inv kp.pk kp.sk b st' := by
  cases q with
  | inl n =>
    have hst' : st' = st :=
      Probability.PMF.snd_eq_of_mem_support_map_pair
        (show (a, st') ∈ ((ProbComp.unifOracle n).map (·, st)).support from hm)
    exact hst' ▸ hst
  | inr q =>
    cases q with
    | enc m₀ m₁ =>
      rcases (PMF.mem_support_map_iff _ _ _).mp hm with ⟨ct, hct, hpair⟩
      obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
      exact hc.enc b kp hkp st m₀ m₁ ct hst hct
    | eval op idxs =>
      change (a, st') ∈ (indCPADOracle scheme kp.pk kp.sk b (.eval op idxs) st).support at hm
      dsimp only [indCPADOracle] at hm
      cases h : idxs.mapM (fun i => st.entries[i]?) with
      | none =>
        rw [h] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)
        exact hst
      | some es =>
        rw [h] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)
        exact hc.eval b kp hkp st op idxs es hst h
    | dec idx =>
      change (a, st') ∈ (indCPADOracle scheme kp.pk kp.sk b (.dec idx) st).support at hm
      dsimp only [indCPADOracle] at hm
      cases h : st.entries[idx]? with
      | none =>
        rw [h] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)
        exact hst
      | some e =>
        rw [h] at hm
        dsimp only at hm
        by_cases heq : e.msg0 = e.msg1
        · rw [ite_eq_left heq] at hm
          rcases (PMF.mem_support_map_iff _ _ _).mp hm with ⟨_, _, hpair⟩
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          exact hst
        · rw [ite_eq_right heq] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)
          exact hst

private theorem indCPADOracle_step_closeTo {M Ct PK SK Op Out : Type} [DecidableEq M]
    {scheme : ApproxHEScheme M Ct PK SK Op Out} {sim : PK → M → PMF Out}
    {Inv : PK → SK → Bool → INDCPADState M Ct → Prop} {δ : ℝ≥0∞}
    (hc : INDCPADSmudgingContract scheme sim Inv δ) (b : Bool)
    {kp : KeyPair PK SK} (hkp : kp ∈ scheme.keyGen.support)
    (q : ℕ ⊕ INDCPADQuery M Op) (st : INDCPADState M Ct) (hst : Inv kp.pk kp.sk b st) :
    CloseTo
      ((OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (indCPADOracle scheme kp.pk kp.sk b) q st).bind fun x => (PMF.pure x.2).map (x.1, ·))
      ((PMF.pure st).bind (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (indCPADSimOracle scheme sim kp.pk kp.sk b) q))
      ((Sum.elim (fun _ => 0) decQueryCost q : ℕ) * δ) := by
  have hbind {α : Type} (p : PMF (α × INDCPADState M Ct)) :
      (p.bind fun x => (PMF.pure x.2).map (x.1, ·)) = p := by
    simp only [pmf_norm, Prod.mk.eta, PMF.bind_pure]
  rw [hbind, PMF.pure_bind]
  cases q with
  | inl n => simp only [Sum.elim_inl, Nat.cast_zero, zero_mul]; exact CloseTo.refl _
  | inr q =>
    cases q with
    | enc m₀ m₁ =>
      simp only [Sum.elim_inr, decQueryCost_enc, Nat.cast_zero, zero_mul,
        indCPADOracle, indCPADSimOracle]
      exact CloseTo.refl _
    | eval op idxs =>
      simp only [Sum.elim_inr, decQueryCost_eval, Nat.cast_zero, zero_mul,
        indCPADOracle, indCPADSimOracle]
      exact CloseTo.refl _
    | dec idx =>
      simp only [Sum.elim_inr, decQueryCost_dec, Nat.cast_one, one_mul,
        indCPADOracle, indCPADSimOracle]
      cases h : st.entries[idx]? with
      | none => exact (CloseTo.refl _).mono zero_le
      | some e =>
        dsimp only
        split_ifs with heq
        · exact (hc.dec b kp hkp st idx e hst h heq).map fun y => (some y, st)
        · exact (CloseTo.refl _).mono zero_le

/-- **Per-world smudging simulation bound**: under `INDCPADSmudgingContract`, for any
`q_D`-decryption-query adversary `A` and bit `b`, the real and simulated IND-CPA^D games are within
statistical distance `q_D * δ`. -/
theorem closeTo_indCPADRealGame_indCPADSimGame {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (sim : PK → M → PMF Out)
    (Inv : PK → SK → Bool → INDCPADState M Ct → Prop) (δ : ℝ≥0∞) (b : Bool)
    (hc : INDCPADSmudgingContract scheme sim Inv δ)
    (A : INDCPADAdversary M Ct PK Op Out) {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    CloseTo (indCPADRealGame scheme b A) (indCPADSimGame scheme sim b A) ((q_D : ℝ≥0∞) * δ) := by
  unfold indCPADRealGame indCPADSimGame
  refine CloseTo.bind_right scheme.keyGen fun kp hkp => ?_
  have hsim := OracleComp.closeTo_run_interpret_simulation_of_invariant
    (cost := Sum.elim (fun _ => 0) decQueryCost)
    (oracle := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
      (indCPADOracle scheme kp.pk kp.sk b))
    (oracle' := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
      (indCPADSimOracle scheme sim kp.pk kp.sk b))
    (relate := PMF.pure) (invariant := Inv kp.pk kp.sk b) (ε := δ)
    (indCPADOracle_preserve_inv hc b hkp) (indCPADOracle_step_closeTo hc b hkp)
    (A kp.pk) (hq kp.pk) ⟨[]⟩ (hc.init b kp hkp)
  have hfst := hsim.map Prod.fst
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  simpa only [pmf_norm, PMF.map_comp, Function.comp_def, PMF.map] using hfst

/-- Concrete two-world smudging statistical-simulation lemma: under `INDCPADSmudgingContract` with
error `δ`, any `q_D`-decryption-query adversary's `IND-CPA^D` advantage is at most its
simulated-decryption advantage `indCPADSimAdvantage` plus `2 * q_D * δ`. When `sim` is realized by
a `ProbComp` sampler, `indCPADSimGame_eq_indCPAGame_toPassiveAdversary` matches the simulated game
law to the passive `IND-CPA` game of `toPassiveAdversary` (without an `IsOraclePPT` efficiency
witness here). -/
theorem indCPADAdvantage_le_sim_add_two_mul {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (sim : PK → M → PMF Out)
    (Inv : PK → SK → Bool → INDCPADState M Ct → Prop) (δ : ℝ≥0)
    (hc : INDCPADSmudgingContract scheme sim Inv δ)
    (A : INDCPADAdversary M Ct PK Op Out) {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage scheme A ≤ indCPADSimAdvantage scheme sim A + 2 * (q_D : ℝ≥0) * δ := by
  have hhop (b : Bool) :
      Game.advantage (indCPADRealGame scheme b A) (indCPADSimGame scheme sim b A) ≤
        (q_D : ℝ≥0) * δ := by
    have h := closeTo_indCPADRealGame_indCPADSimGame scheme sim Inv δ b hc A hq
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul] at h
    exact Game.closeTo_iff_advantage_le.mp h
  have hmid :
      Game.advantage (indCPADSimGame scheme sim false A) (indCPADSimGame scheme sim true A) ≤
        indCPADSimAdvantage scheme sim A := le_rfl
  unfold indCPADAdvantage
  game_trans [indCPADSimGame scheme sim false A, indCPADSimGame scheme sim true A]
    using [hhop false, hmid, hhop true]

/-- Concrete single-world guessing-advantage statistical-simulation lemma: under a uniform hidden
challenge bit `b`, the guessing advantage of any `q_D`-decryption-query adversary in `IND-CPA^D`
is at most its simulated-decryption guessing advantage plus `q_D * δ` (with no factor of `2`). -/
theorem indCPADGuessAdvantage_le_sim_add_mul {M Ct PK SK Op Out : Type} [DecidableEq M]
    (scheme : ApproxHEScheme M Ct PK SK Op Out) (sim : PK → M → PMF Out)
    (Inv : PK → SK → Bool → INDCPADState M Ct → Prop) (δ : ℝ≥0)
    (hc : INDCPADSmudgingContract scheme sim Inv δ)
    (A : INDCPADAdversary M Ct PK Op Out) {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    Game.guessingAdvantage (indCPADGuessGame scheme A) ≤
      Game.guessingAdvantage (indCPADSimGuessGame scheme sim A) + (q_D : ℝ≥0) * δ := by
  have hclose :
      CloseTo (indCPADGuessGame scheme A) (indCPADSimGuessGame scheme sim A)
        (((q_D : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) := by
    unfold indCPADGuessGame indCPADSimGuessGame
    refine CloseTo.bind_right (PMF.uniformOfFintype Bool) fun b _ => ?_
    have h := closeTo_indCPADRealGame_indCPADSimGame scheme sim Inv δ b hc A hq
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul] at h
    exact h.map fun guess => decide (guess = b)
  have hadv := Game.closeTo_iff_advantage_le.mp hclose
  exact ((Game.advantage_triangle _ _ _).trans (add_le_add hadv le_rfl)).trans_eq (add_comm _ _)

/-! ### 4. CKKS Noise-Flooding Simulation Bound and Approximate Correctness -/

/-- Plaintext polynomial in `Negacyclic ℤ d` with coefficient magnitude bounded by `M_max`. -/
@[ext]
structure BoundedPoly (d M_max : ℕ) where
  /-- Underlying integer negacyclic polynomial. -/
  poly : Negacyclic ℤ d
  /-- Coefficientwise `ℓ_∞` magnitude bound. -/
  bound : ∀ i : Fin d, |poly.coeffs i| ≤ (M_max : ℤ)

instance {d M_max : ℕ} : DecidableEq (BoundedPoly d M_max) :=
  fun a b => decidable_of_iff (a.poly = b.poly)
    ⟨fun h => BoundedPoly.ext h, congrArg BoundedPoly.poly⟩

/-- Noise-flooded CKKS decryption program: computes `centerLiftPoly (ct.phase s)` and adds uniform
smudging noise from `sampleBox (Fin d) B_sm`. -/
@[expose] noncomputable def ckksFloodedDecComp {d q : ℕ} (B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) : ProbComp (Negacyclic ℤ d) := do
  let v ← sampleBox (Fin d) B_sm
  return centerLiftPoly (ct.phase s) + Negacyclic.ofCoeffs v

/-- Ideal plaintext-only flooded decryption simulator: adds fresh uniform smudging noise from
`sampleBox (Fin d) B_sm` directly to the plaintext `m`, independent of `s` and `ct`. -/
@[expose] noncomputable def ckksIdealDecComp {d M_max : ℕ} (B_sm : ℕ)
    (m : BoundedPoly d M_max) : ProbComp (Negacyclic ℤ d) := do
  let v ← sampleBox (Fin d) B_sm
  return m.poly + Negacyclic.ofCoeffs v

/-- Coefficientwise approximate correctness of noise-flooded CKKS decryption `ckksFloodedDecComp`:
for any ciphertext with exact phase `m + e`, no wrap-around `|(m + e)_i| < q / 2`, and
`|e_i| ≤ B_e`, every supported output `y` satisfies `|(y - m).coeffs i| ≤ B_e + B_sm`. -/
theorem ckksFloodedDecComp_coeff_error_le {d q B_e B_sm : ℕ}
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m e : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly (m + e))
    (hnowrap : ∀ i : Fin d, |((m + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ))
    {y : Negacyclic ℤ d} (hy : y ∈ (ProbComp.eval (ckksFloodedDecComp B_sm s ct)).support)
    (i : Fin d) :
    |(y - m).coeffs i| ≤ (B_e : ℤ) + (B_sm : ℤ) := by
  rw [ckksFloodedDecComp] at hy
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  rw [hph, CKKS.centerLiftPoly_castPoly_eq_of_real hnowrap]
  have hsub : (m + e + Negacyclic.ofCoeffs v - m).coeffs i = e.coeffs i + v i := by
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply]
    ring
  rw [hsub]
  exact (abs_add_le (e.coeffs i) (v i)).trans
    (add_le_add (he i) ((mem_support_eval_sampleBox_iff.mp hv) i))

/-- Decoded-slot approximate correctness of noise-flooded CKKS decryption `ckksFloodedDecComp`:
under exact phase `m + e`, no wrap-around, and `|e_i| ≤ B_e`, applying `CKKS.decode hd Δ`
(`Δ > 0`, `d ≠ 0`) to any supported flooded output `y` approximates `CKKS.decode hd Δ m` to
within `d * (B_e + B_sm) / Δ` in every complex slot `j`. -/
theorem ckksFloodedDecComp_decode_error_le {d q B_e B_sm : ℕ} (hd : d ≠ 0) {Δ : ℝ}
    (hΔ : 0 < Δ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m e : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly (m + e))
    (hnowrap : ∀ i : Fin d, |((m + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ))
    {y : Negacyclic ℤ d} (hy : y ∈ (ProbComp.eval (ckksFloodedDecComp B_sm s ct)).support)
    (j : Fin (d / 2)) :
    ‖CKKS.decode hd Δ y j - CKKS.decode hd Δ m j‖ ≤
      (d : ℝ) * ((B_e : ℝ) + (B_sm : ℝ)) / Δ := by
  have hdiff : CKKS.decode hd Δ y j - CKKS.decode hd Δ m j =
      ((Δ : ℂ)⁻¹) * CKKS.embedInt hd (y - m) j := by
    rw [CKKS.decode_apply, CKKS.decode_apply, ← CKKS.embedInt_apply, ← CKKS.embedInt_apply,
      map_sub, Pi.sub_apply, mul_sub]
  rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hΔ.le
  exact CKKS.norm_embedInt_le hd (y - m) (B := (B_e : ℝ) + (B_sm : ℝ))
    (fun i => by exact_mod_cast ckksFloodedDecComp_coeff_error_le s ct m e hph hnowrap he hy i) j

/-- Single-query CKKS noise-flooding bound via `ThresholdFHE.polySmudging_closeTo`: for any
ciphertext with no-wrap phase `m + e` and `‖e‖_∞ ≤ B_e`, flooded decryption is within
`(d * B_e) / (2 * B_sm + 1)` of `ckksIdealDecComp`. -/
theorem closeTo_ckksFloodedDec_ideal {d q M_max B_e B_sm : ℕ}
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : BoundedPoly d M_max)
    (e : Negacyclic ℤ d) (hph : ct.phase s = castPoly (m.poly + e))
    (hnowrap : ∀ i : Fin d, |((m.poly + e).coeffs i : ℝ)| < (q : ℝ) / 2)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ)) :
    CloseTo (ProbComp.eval (ckksFloodedDecComp B_sm s ct))
      (ProbComp.eval (ckksIdealDecComp B_sm m))
      ((((d : ℝ≥0) * B_e / (2 * B_sm + 1) : ℝ≥0)) : ℝ≥0∞) := by
  have hsm := (polySmudging_closeTo (B_sm := B_sm) e he).symm.map (fun x => m.poly + x)
  have hL : ((polyUniformPMF d B_sm).map (· + e)).map (fun x => m.poly + x) =
      ProbComp.eval (ckksFloodedDecComp B_sm s ct) := by
    rw [ckksFloodedDecComp, polyUniformPMF, hph, CKKS.centerLiftPoly_castPoly_eq_of_real hnowrap]
    simp only [pmf_norm, Function.comp_def, PMF.map]
    congr 1
    funext v
    congr 1
    ring
  have hR : (polyUniformPMF d B_sm).map (fun x => m.poly + x) =
      ProbComp.eval (ckksIdealDecComp B_sm m) := by
    rw [ckksIdealDecComp, polyUniformPMF]
    simp only [pmf_norm, Function.comp_def, PMF.map]
  rw [hL, hR] at hsm
  refine hsm.mono (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.coe_div (by positivity)]
  have hnumR : ((d : ℝ) * (B_e : ℝ)) = ((d * B_e : ℕ) : ℝ) := by
    push_cast
    rfl
  have hnumNN : ((d : ℝ≥0) * (B_e : ℝ≥0)) = ((d * B_e : ℕ) : ℝ≥0) := by
    push_cast
    rfl
  have hdenR : (2 * (B_sm : ℝ) + 1 : ℝ) = ((2 * B_sm + 1 : ℕ) : ℝ) := by
    push_cast
    rfl
  have hdenNN : (2 * (B_sm : ℝ≥0) + 1 : ℝ≥0) = ((2 * B_sm + 1 : ℕ) : ℝ≥0) := by
    push_cast
    rfl
  congr 1
  · rw [hnumR, hnumNN, ENNReal.ofReal_natCast, ENNReal.coe_natCast]
  · rw [hdenR, hdenNN, ENNReal.ofReal_natCast, ENNReal.coe_natCast]

/-- Fresh-encryption noise-flooded CKKS `ApproxHEScheme` over bounded plaintexts `BoundedPoly d
M_max` (`PK = Unit` symmetric-key, `Op = Empty`, un-decoded `Negacyclic ℤ d` output), decrypting
via `ckksFloodedDecComp B_sm`. -/
@[expose] noncomputable def ckksFloodedFreshScheme {d q M_max : ℕ} [NeZero q] (B_sm : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (BoundedPoly d M_max) (Ciphertext d q) Unit (Negacyclic (ZMod q) d)
      Empty (Negacyclic ℤ d) where
  keyGen := secretLaw.map fun s => ⟨(), s⟩
  enc _ s m := do
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
    let e ← errorIntLaw
    return CKKS.encrypt s a m.poly e
  evalPlain op _ := op.elim
  evalCt _ op _ := op.elim
  dec s ct := ProbComp.eval (ckksFloodedDecComp B_sm s ct)

/-- Paired approximate correctness of `ckksFloodedFreshScheme` on fresh encryptions: under the
same noise bound `‖e‖_∞ ≤ B_e` and no-wrap condition `2 * (M_max + B_e) < q` as
`indCPADAdvantage_ckksFloodedFreshScheme_le`, every supported ciphertext `ct` and flooded
decryption output `y` satisfy coefficientwise error `≤ B_e + B_sm` and, for `d ≠ 0` and `Δ > 0`,
complex-slot `CKKS.decode` error `≤ d * (B_e + B_sm) / Δ`. -/
theorem ckksFloodedFreshScheme_dec_error_le {d q M_max B_e B_sm : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ))
    (hnowrap : 2 * (M_max + B_e) < q)
    (s : Negacyclic (ZMod q) d) (m : BoundedPoly d M_max) {ct : Ciphertext d q}
    (hct : ct ∈ ((ckksFloodedFreshScheme B_sm secretLaw errorIntLaw).enc () s m).support)
    {y : Negacyclic ℤ d}
    (hy : y ∈ ((ckksFloodedFreshScheme (M_max := M_max) B_sm secretLaw errorIntLaw).dec
      s ct).support) :
    (∀ i : Fin d, |(y - m.poly).coeffs i| ≤ (B_e : ℤ) + (B_sm : ℤ)) ∧
    (∀ (hd : d ≠ 0) {Δ : ℝ}, 0 < Δ → ∀ j : Fin (d / 2),
      ‖CKKS.decode hd Δ y j - CKKS.decode hd Δ m.poly j‖ ≤
        (d : ℝ) * ((B_e : ℝ) + (B_sm : ℝ)) / Δ) := by
  dsimp only [ckksFloodedFreshScheme] at hct hy
  supp_cases hct with ⟨a, e, he, rfl⟩
  have hnw : ∀ i : Fin d, |((m.poly + e).coeffs i : ℝ)| < (q : ℝ) / 2 := fun i => by
    rw [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
    cast_linarith [m.bound i, herr e he i, hnowrap,
      abs_add_le (m.poly.coeffs i : ℝ) (e.coeffs i : ℝ)]
  exact ⟨fun i => ckksFloodedDecComp_coeff_error_le s _ m.poly e (CKKS.phase_encrypt _ _ _ _)
      hnw (herr e he) hy i,
    fun hd _ hΔ j => ckksFloodedDecComp_decode_error_le hd hΔ s _ m.poly e
      (CKKS.phase_encrypt _ _ _ _) hnw (herr e he) hy j⟩

/-- Concrete CKKS noise-flooding statistical-simulation lemma (symmetric-key `PK = Unit`, fresh
encryptions `Op = Empty`, un-decoded `Negacyclic ℤ d` decryption output): this is a concrete
`Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` step, not an end-to-end computational `IND-CPA^D` security
theorem (it provides no `IsOraclePPT` witness for `toPassiveAdversary` and does not compose with a
multi-query RLWE / Module-LWE passive `IND-CPA` bound). When fresh noise satisfies `‖e‖_∞ ≤ B_e`
and `2 * (M_max + B_e) < q`, any `q_D`-decryption-query adversary's `IND-CPA^D` advantage against
`ckksFloodedFreshScheme B_sm` is bounded by `indCPADSimAdvantage` (matching the passive game law
of `toPassiveAdversary` by `indCPADSimGame_eq_indCPAGame_toPassiveAdversary`) plus
`2 * q_D * (d * B_e / (2 * B_sm + 1))`. Pair with `ckksFloodedFreshScheme_dec_error_le` in the
precision-preserving regime `B_e ≪ B_sm ≪ M_max < q / 2`. -/
theorem indCPADAdvantage_ckksFloodedFreshScheme_le {d q M_max B_e B_sm : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ))
    (hnowrap : 2 * (M_max + B_e) < q)
    (A : INDCPADAdversary (BoundedPoly d M_max) (Ciphertext d q) Unit Empty (Negacyclic ℤ d))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (ckksFloodedFreshScheme (M_max := M_max) B_sm secretLaw errorIntLaw) A ≤
      indCPADSimAdvantage (ckksFloodedFreshScheme (M_max := M_max) B_sm secretLaw errorIntLaw)
        (fun _ m => ProbComp.eval (ckksIdealDecComp B_sm m)) A +
      2 * (q_D : ℝ≥0) * ((d * B_e : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0)) := by
  let Inv : Unit → Negacyclic (ZMod q) d → Bool →
      INDCPADState (BoundedPoly d M_max) (Ciphertext d q) → Prop :=
    fun _ s b st => ∀ entry ∈ st.entries, ∃ e : Negacyclic ℤ d,
      entry.ct.phase s = castPoly ((if b then entry.msg1 else entry.msg0).poly + e) ∧
      ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ)
  have hcontract :
      INDCPADSmudgingContract (ckksFloodedFreshScheme (M_max := M_max) B_sm secretLaw errorIntLaw)
        (fun _ m => ProbComp.eval (ckksIdealDecComp B_sm m)) Inv
        ((((d : ℝ≥0) * B_e / (2 * B_sm + 1) : ℝ≥0)) : ℝ≥0∞) :=
    { init := fun _ _ _ entry hmem => by simp at hmem
      enc := fun b kp _ st m₀ m₁ ct hst hct entry hmem => by
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact hst entry hmem
        · dsimp only [ckksFloodedFreshScheme] at hct
          supp_cases hct with ⟨a, e, he, rfl⟩
          exact ⟨e, CKKS.phase_encrypt _ _ _ _, herr e he⟩
      eval := fun _ _ _ _ op _ _ _ _ => op.elim
      dec := fun b kp _ st idx entry hst hidx heq => by
        obtain ⟨e, hph, he_bd⟩ := hst entry (List.mem_of_getElem? hidx)
        have hmsg : (if b then entry.msg1 else entry.msg0) = entry.msg0 := by
          cases b <;> simp [heq]
        rw [hmsg] at hph
        have hnw : ∀ i : Fin d, |((entry.msg0.poly + e).coeffs i : ℝ)| < (q : ℝ) / 2 := fun i => by
          rw [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
          cast_linarith [entry.msg0.bound i, he_bd i, hnowrap,
            abs_add_le (entry.msg0.poly.coeffs i : ℝ) (e.coeffs i : ℝ)]
        exact closeTo_ckksFloodedDec_ideal kp.sk entry.ct entry.msg0 e hph hnw he_bd }
  exact indCPADAdvantage_le_sim_add_two_mul
    (ckksFloodedFreshScheme B_sm secretLaw errorIntLaw)
    (fun _ m => ProbComp.eval (ckksIdealDecComp B_sm m)) Inv
    ((d * B_e : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0)) hcontract A hq

end Cslib.Crypto.RLWE.CKKSAndTFHE
