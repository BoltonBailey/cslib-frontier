/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontierTests.Crypto.MerkleTestHash
import CslibFrontier.Tactic.PPT
import CslibFrontier.Crypto.Computational.Kilian.Concrete
import CslibFrontier.Crypto.Computational.Kilian.MicaliSoundness
import CslibFrontier.Computability.Complexity.Problems.SAT.Relation

/-!
# Kilian Interactive Argument Tests

Consolidated concrete, encoding, soundness, succinctness, rewinding extraction, knowledge,
and NP witness-compilation regression tests for Kilian's protocol.
-/

section

namespace CslibFrontierTests.Crypto.Kilian

open Cslib Cslib.Complexity Cslib.Crypto Turing.MultiTapeTM
open CslibFrontierTests.Crypto.MerkleTestHash

/-- A hash with digests of the key's length. -/
abbrev kHash : List Bool → List Bool → List Bool := keyedPolyHash

/-- A toy PCP verifier: one random bit chooses the address `1000` or `5`, and the bit read must be
`true`. -/
def toyVerifier : PCPVerifier (List Bool) where
  coins _ := 1
  queries := fun (_, ρ) => [if ρ.headD false then 5 else 1000]
  verdict := fun x => x.answers == [true]

/-- The statement. -/
abbrev x : List Bool := [true, false]

/-- The key at security parameter `2`. -/
abbrev key : List Bool := [false, true]

/-- Both random strings, one repetition each. -/
abbrev challenges : List (List Bool) := [[false], [true]]

-- The compact table has the two addresses, and the tree over it has depth one.
example : toyVerifier.queryTable x = [1000, 5] := by decide
example : kilianDepth toyVerifier x = 1 := by decide
example : kilianPosition toyVerifier x 5 = 1 := by decide

-- The all-`true` table is a witness; a table with a `false` entry is not.
example : toyVerifier.tableVerifier (x, [true, true]) = true := by decide
example : toyVerifier.tableVerifier (x, [true, false]) = false := by decide

-- The honest prover is accepted on the witness table.
example : kilianVerify kHash toyVerifier key x (kilianCommit kHash toyVerifier key x [true, true])
    challenges (kilianRespond kHash toyVerifier key x [true, true] challenges) = true := by
  decide

-- The same, from the completeness theorem, which also covers a table longer than the address
-- table: `[true, true, false]` is a witness, since its padding is never read. A shorter table is
-- read with `false` for the missing entries, so `[true]` is not a witness.
example : kilianVerify kHash toyVerifier key x
    (kilianCommit kHash toyVerifier key x [true, true, false]) challenges
    (kilianRespond kHash toyVerifier key x [true, true, false] challenges) = true :=
  kilianVerify_kilianRespond (by decide) key (length_keyedPolyHash key) (by decide)

example : toyVerifier.tableVerifier (x, [true]) = false := by decide

/-- The honest response on the witness table. -/
abbrev honest : KilianResponse := kilianRespond kHash toyVerifier key x [true, true] challenges

/-- The honest root on the witness table. -/
abbrev root : List Bool := kilianCommit kHash toyVerifier key x [true, true]

-- Flipping the bit opened in the second repetition is rejected by the Merkle check (and by the
-- PCP verifier).
example : kilianVerify kHash toyVerifier key x root challenges
    [honest.getD 0 [], [⟨false, ((honest.getD 1 []).getD 0 ⟨false, []⟩).path⟩]] = false := by
  decide

-- Opening the right bit with a path of the wrong length is rejected.
example : kilianVerify kHash toyVerifier key x root challenges
    [honest.getD 0 [], [⟨true, []⟩]] = false := by decide

-- A missing repetition, or a missing opening, is rejected.
example : kilianVerify kHash toyVerifier key x root challenges [honest.getD 0 []] = false := by
  decide
example : kilianVerify kHash toyVerifier key x root challenges [honest.getD 0 [], []] = false := by
  decide

-- An honest commitment to a table that the PCP verifier rejects is rejected on the random string
-- that reads the `false` entry, although every opening is consistent with the root.
example : kilianCheck kHash toyVerifier key x (kilianCommit kHash toyVerifier key x [true, false])
    [true] (kilianOpen kHash toyVerifier key x [true, false] [true]) = false := by decide
example : kilianCheck kHash toyVerifier key x (kilianCommit kHash toyVerifier key x [true, false])
    [false] (kilianOpen kHash toyVerifier key x [true, false] [false]) = true := by decide

-- Perfect completeness of the honest execution, at every security parameter.
example (n : ℕ) :
    ProbComp.eval (kilianHonestGame kHash toyVerifier x [true, true] n) = PMF.pure true :=
  eval_kilianHonestGame kHash toyVerifier length_keyedPolyHash (by decide) n

-- Extensionality and compositional polynomial-time certificates for `encKilianOpening`.
example (o₁ o₂ : MerkleOpening Bool) (hbit : o₁.leaf = o₂.leaf) (hpath : o₁.path = o₂.path) :
    o₁ = o₂ := by
  ext1 <;> assumption

example : ComputableInPolyTime
    (fun p : Bool × MerkleOpening Bool => (⟨!p.1, p.2.path⟩ : MerkleOpening Bool))
    (encProd encBool encKilianOpening) encKilianOpening := by
  fun_prop

example : ComputableInPolyTime (fun o : MerkleOpening Bool => o.leaf) encKilianOpening encBool := by
  fun_prop

-- Encoded words unchanged: an opening keeps the former `KilianOpening` layout, the framed bit
-- followed by the framed path.
example (o : MerkleOpening Bool) :
    encKilianOpening o = encProd encBool (encList encBits) (o.leaf, o.path) := rfl

-- Encoded words unchanged: the verifier's view and the honest prover's input keep the former
-- `encKilianInput` layouts, the framed key, the framed statement and the last word.
example {α : Type} (enc : α ↪ List Bool) (v : KilianView α) :
    encKilianView enc v = encProd (encProd encBits (encProd enc encBits))
      (encProd (encList encBits) encKilianResponse)
      ((v.key, v.stmt, v.root), v.challenges, v.response) := rfl
example {α : Type} (enc : α ↪ List Bool) (p : KilianProverInput α) :
    encKilianProverInput enc p = encProd encBits (encProd enc encBits) (p.key, p.stmt, p.table) :=
  rfl

-- The field rules of `encKilianView` read the claim through the parent projection.
example {α : Type} (enc : α ↪ List Bool) : ComputableInPolyTime
    (fun v : KilianView α => (v.key, v.response)) (encKilianView enc)
    (encProd encBits encKilianResponse) := by
  fun_prop

end CslibFrontierTests.Crypto.Kilian

end

section

namespace CslibFrontierTests.Crypto.KilianSoundness

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- A hash that ignores its message. -/
def constHash (k _ : List Bool) : List Bool := k

/-- A hash that returns its message. -/
def idHash (_ x : List Bool) : List Bool := x

/-- A PCP verifier that accepts everything: one random bit chooses the address `1000` or `5`. -/
def trivialVerifier : PCPVerifier (List Bool) where
  coins _ := 1
  queries := fun (_, ρ) => [if ρ.headD false then 5 else 1000]
  verdict _ := true

/-- The statement. -/
abbrev x : List Bool := [true, false]

/-- The key. -/
abbrev key : List Bool := [false, true]

/-- Under `constHash`, the root of every tree is the key, and so is every path label. -/
abbrev root : List Bool := key

/-- Two runs on the same random string, opening its position to different bits. -/
abbrev response₁ : KilianResponse := [[⟨true, [key]⟩]]
abbrev response₂ : KilianResponse := [[⟨false, [key]⟩]]

-- Both runs are accepted.
example : kilianVerify constHash trivialVerifier key x root [[true]] response₁ = true := by decide
example : kilianVerify constHash trivialVerifier key x root [[true]] response₂ = true := by decide

-- The adversary finds the conflict, and its output breaks position binding.
example : kilianConflict trivialVerifier x (kilianOpenings trivialVerifier x [[true]] response₁)
    (kilianOpenings trivialVerifier x [[true]] response₂) =
      some ((5, ⟨true, [key]⟩), (5, ⟨false, [key]⟩)) := by decide
example : merkleBreaksBinding constHash (fun _ leaf => leaf.length == 1) 2 key
    (kilianBindingOutput trivialVerifier x root
    (kilianOpenings trivialVerifier x [[true]] response₁)
    (kilianOpenings trivialVerifier x [[true]] response₂)) = true := by decide

-- Two honest runs on different random strings under `idHash` open different positions with no
-- conflict; the fallback output does not break binding.
example : kilianConflict trivialVerifier x
    (kilianOpenings trivialVerifier x [[false]]
      (kilianRespond idHash trivialVerifier key x [true, true] [[false]]))
    (kilianOpenings trivialVerifier x [[true]]
      (kilianRespond idHash trivialVerifier key x [true, true] [[true]])) = none := by decide
example : merkleBreaksBinding idHash (fun _ leaf => leaf.length == 1) 2 key
    (kilianBindingOutput trivialVerifier x
    (kilianCommit idHash trivialVerifier key x [true, true])
    (kilianOpenings trivialVerifier x [[false]]
      (kilianRespond idHash trivialVerifier key x [true, true] [[false]]))
    (kilianOpenings trivialVerifier x [[true]]
      (kilianRespond idHash trivialVerifier key x [true, true] [[true]]))) = false := by decide

/-- A prover that always claims `x` with the key as its root, and answers nothing. -/
def constantProver : KilianProver (List Bool) where
  commit _ k := pure { stmt := x, root := k, state := [] }
  answer _ _ ρs := pure (ρs.map fun _ => [])

-- Its two stages are strict PPT, so the hypothesis of `HashFamily.kilianSound` can be met.
example : constantProver.IsPPT encBits where
  commit := by
    unfold constantProver
    ppt
  answer := by
    unfold constantProver
    ppt

-- Encoded words unchanged: a commitment keeps the former `((x, root), state)` layout.
example {α : Type} (enc : α ↪ List Bool) (c : KilianCommitment α) :
    encKilianCommitment enc c = encProd (encProd enc encBits) encBits ((c.stmt, c.root), c.state) :=
  rfl

end CslibFrontierTests.Crypto.KilianSoundness

end

section

namespace CslibFrontierTests.Crypto.KilianSuccinct

open Cslib Cslib.Complexity Cslib.Crypto

/-- A hash with `k.length`-bit digests: the key itself. -/
def constHash (k _ : List Bool) : List Bool := k

theorem length_constHash (k x : List Bool) : (constHash k x).length = k.length := rfl

/-- A toy PCP verifier: one random bit chooses the address `1000` or `5`, and the bit read must be
`true`. -/
def toyVerifier : PCPVerifier (List Bool) where
  coins _ := 1
  queries := fun (_, ρ) => [if ρ.headD false then 5 else 1000]
  verdict := fun x => x.answers == [true]

/-- The statement. -/
abbrev x : List Bool := [true, false]

/-- The key at security parameter `2`. -/
abbrev key : List Bool := [false, true]

/-- Both random strings. -/
abbrev challenges : List (List Bool) := [[false], [true]]

-- The table has `2 ^ 1 * 1` entries and the tree depth `1 + ⌈log₂ 1⌉`.
example : (toyVerifier.queryTable x).length = 2 := by decide
example : kilianDepth toyVerifier x = 1 := by decide

-- The honest transcript has twelve payload bits: two openings of one bit and one two-bit label.
example : kilianResponseBits (kilianRespond constHash toyVerifier key x [true, true] challenges) =
    6 := by decide
example : kilianCommunication key (kilianCommit constHash toyVerifier key x [true, true]) challenges
    (kilianRespond constHash toyVerifier key x [true, true] challenges) = 12 := by decide

-- The general bound is attained here.
example : kilianCommunication key (kilianCommit constHash toyVerifier key x [true, true]) challenges
    (kilianRespond constHash toyVerifier key x [true, true] challenges) ≤
      2 * 2 + 2 * 1 + 2 * (1 * (1 + (1 + Nat.clog 2 1) * 2)) :=
  kilianCommunication_honest_le length_constHash rfl rfl (by decide) (q := 1)
    (fun _ _ => by simp [toyVerifier])

example : 2 * 2 + 2 * 1 + 2 * (1 * (1 + (1 + Nat.clog 2 1) * 2)) = 12 := by decide

end CslibFrontierTests.Crypto.KilianSuccinct

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.KilianExtraction

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-- Key-returning hash used solely to exercise deterministic Merkle/Kilian extraction. -/
def constHash (k _ : List Bool) : List Bool := k

theorem length_constHash (k x : List Bool) : (constHash k x).length = k.length := rfl

theorem polyTime_constHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => constHash p.1 p.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.fst encBits encBits

/-- A one-coin, one-query PCP verifier whose `queryTable` has 2 entries (`[1000, 5]`). -/
def toyVerifier : PCPVerifier (List Bool) where
  coins _ := 1
  queries := fun (_, ρ) => [if ρ.headD false then 5 else 1000]
  verdict := fun x => x.answers == [true]

theorem polyTime_toyVerifier : toyVerifier.PolyTime encBits where
  coins := by unfold toyVerifier; fun_prop
  queries := by unfold toyVerifier; fun_prop
  verdict := by unfold toyVerifier; fun_prop

/-- A strict PPT prover matching `KilianSoundness.constantProver`. -/
def constantProver : KilianProver (List Bool) where
  commit _ k := pure { stmt := [true, false], root := k, state := [] }
  answer _ _ ρs := pure (ρs.map fun _ => [])

theorem isPPT_constantProver : constantProver.IsPPT encBits where
  commit := by unfold constantProver; ppt
  answer := by unfold constantProver; ppt

/-- A second strict PPT prover claiming `[true]` (distinct from `constantProver`). -/
def altConstantProver : KilianProver (List Bool) where
  commit _ k := pure { stmt := [true], root := k, state := [] }
  answer _ _ ρs := pure (ρs.map fun _ => [])

theorem isPPT_altConstantProver : altConstantProver.IsPPT encBits where
  commit := by unfold altConstantProver; ppt
  answer := by unfold altConstantProver; ppt

/-- Non-trivial concrete NP relation: words starting with `true`, certificate `[true]`. -/
noncomputable def headTrueRel : NPRelation encBits where
  certLength := 1
  verifier := fun (x, w) => x.headD false && w.headD false
  computableInPolyTime_verifier := by fun_prop

theorem headTrueRel_witness : headTrueRel.IsWitness [true] [true] := by
  simp [headTrueRel, NPRelation.IsWitness]

-- Concrete Merkle vector reconstruction on two honest one-bit leaves.
example :
    let key : List Bool := [true]
    let leaves : List (List Bool) := [[false], [true]]
    let root := merkleRoot constHash key leaves
    let openings : List MerkleIndexedOpening :=
      [ { position := 0, opening := ⟨[false], merklePath constHash key leaves 0⟩ },
        { position := 1, opening := ⟨[true], merklePath constHash key leaves 1⟩ } ]
    merkleExtractVector 2 [false] (merkleVerifiedOpenings constHash key 1 2 root openings) =
      [[false], [true]] ∧
    merkleBreaksBinding constHash (fun _ leaf => leaf.length == 1) 1 key
      (merkleVectorBindingOutput root
        (merkleVerifiedOpenings constHash key 1 2 root openings)) = false := by
  decide

-- Concrete conflicting openings of position `0` under `constHash [true]` break binding and yield
-- a concrete collision via `isCollision_of_merkleBreaksBinding`.
example :
    let key : List Bool := [true]
    let root : List Bool := [true]
    let openings : List MerkleIndexedOpening :=
      [ { position := 0, opening := ⟨[false], [[true]]⟩ },
        { position := 0, opening := ⟨[true], [[true]]⟩ } ]
    let verified := merkleVerifiedOpenings constHash key 1 2 root openings
    let out := merkleVectorBindingOutput root verified
    merkleBreaksBinding constHash (fun _ leaf => leaf.length == 1) 1 key out = true ∧
    ∃ c₁ c₂, constHash key c₁ = constHash key c₂ ∧ c₁ ≠ c₂ := by
  have hbrk :
      let key : List Bool := [true]
      let root : List Bool := [true]
      let openings : List MerkleIndexedOpening :=
        [ { position := 0, opening := ⟨[false], [[true]]⟩ },
          { position := 0, opening := ⟨[true], [[true]]⟩ } ]
      let verified := merkleVerifiedOpenings constHash key 1 2 root openings
      let out := merkleVectorBindingOutput root verified
      merkleBreaksBinding constHash (fun _ leaf => leaf.length == 1) 1 key out = true := by
    decide
  refine ⟨hbrk, ?_⟩
  have hcol := isCollision_of_merkleBreaksBinding (H := constHash) length_constHash (n := 1)
    (k := [true]) rfl hbrk
  rw [isCollision_eq_true_iff] at hcol
  rcases hcol with ⟨-, -, hne, heq⟩
  exact ⟨_, _, heq, hne⟩

-- Concrete honest Kilian run reconstruction with `kilianExtractTableFromRuns`.
example :
    let key : List Bool := [false, true]
    let x : List Bool := [true, false]
    let root := kilianCommit constHash toyVerifier key x [true, true]
    let run : KilianChallengeRun :=
      { challenges := [[false], [true]],
        response := kilianRespond constHash toyVerifier key x [true, true] [[false], [true]] }
    let table := kilianExtractTableFromRuns constHash toyVerifier key x root [run]
    table = [true, true] ∧
    toyVerifier.accepts x (toyVerifier.proofOfTable x table) [false] = true ∧
    toyVerifier.accepts x (toyVerifier.proofOfTable x table) [true] = true := by
  have htab :
      let key : List Bool := [false, true]
      let x : List Bool := [true, false]
      let root := kilianCommit constHash toyVerifier key x [true, true]
      let run : KilianChallengeRun :=
        { challenges := [[false], [true]],
          response := kilianRespond constHash toyVerifier key x [true, true] [[false], [true]] }
      kilianExtractTableFromRuns constHash toyVerifier key x root [run] = [true, true] := by
    decide
  refine ⟨htab, ?_, ?_⟩ <;>
    · rw [htab, PCPVerifier.accepts_proofOfTable _ _ _ (by decide)]
      decide

/-- A one-coin verifier querying address `0` and comparing against the coin bit, used to exercise
conflicting accepted runs across different coins. -/
def coinEchoVerifier : PCPVerifier (List Bool) where
  coins _ := 1
  queries := fun (_, _) => [0]
  verdict := fun x => x.answers == [x.random.headD false]

-- Conflicting accepted Kilian runs under `constHash` trigger `kilianRunsBindingOutput`!
example :
    let key : List Bool := [true]
    let x : List Bool := [true]
    let root : List Bool := [true]
    let run₀ : KilianChallengeRun :=
      { challenges := [[false]], response := [[⟨false, [[true]]⟩]] }
    let run₁ : KilianChallengeRun :=
      { challenges := [[true]], response := [[⟨true, [[true]]⟩]] }
    merkleBreaksBinding constHash (fun _ leaf => leaf.length == 1) 1 key
      (kilianRunsBindingOutput constHash coinEchoVerifier key x root [run₀, run₁]) = true := by
  decide

-- Efficiency certificates on `toyVerifier` and `constantProver`.
example :
    let T : ℕ → ℕ := fun n => n * (n + 1)
    IsPPT (encKilianExtractedTable encBits) (kilianTableExtractor constHash toyVerifier
      constantProver T) ∧
    IsPPT encMerkleBindingOutput (kilianExtractorBindingAdversary constHash toyVerifier
      constantProver T) := by
  have hT : ComputableInPolyTime (fun n : ℕ => n * (n + 1)) encUnary encUnary := by fun_prop
  exact ⟨isPPT_kilianTableExtractor polyTime_constHash length_constHash polyTime_toyVerifier
      (c := 1) (fun _ => by simp [toyVerifier]) isPPT_constantProver hT,
    isPPT_kilianExtractorBindingAdversary polyTime_constHash length_constHash polyTime_toyVerifier
      (c := 1) (fun _ => by simp [toyVerifier]) isPPT_constantProver hT⟩

-- Finite-parameter instantiation of `succProbability_kilianAcceptGame_le_extracted`.
example :
    (ProbComp.eval (kilianAcceptGame constHash toyVerifier constantProver 2) true).toReal ≤
      ((1 : ℝ) / 2) ^ 2 + (2 : ℝ) * (1 / 4) + (2 : ℝ) * (1 - 1 / 4) ^ 8 +
        (ProbComp.eval (merkleBindingGame constHash (fun _ leaf => leaf.length == 1)
          (kilianExtractorBindingAdversary constHash toyVerifier constantProver (fun _ => 8))
          2) true).toReal +
        (ProbComp.eval (kilianExtractionFracGame constHash toyVerifier constantProver
          (fun _ => 8) 1 2 2) true).toReal := by
  have h := succProbability_kilianAcceptGame_le_extracted (H := constHash) (V := toyVerifier)
    (P := constantProver) (fun _ => 8) 1 2 2 2 (θ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) fun _ _ _ _ => by simp [toyVerifier]
  exact_mod_cast h

-- Non-vacuous `HashFamily.kilianTableExtraction_npRelation` client on `headTrueRel`: one
-- prover-independent attempt schedule `T` applies uniformly to two distinct strict PPT provers
-- (`constantProver` and `altConstantProver`) for the coupled single-`(k, cm)` failure game.
example {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    ∃ (V : PCPVerifier (List Bool)) (compile : List Bool × List Bool → List Bool) (T : ℕ → ℕ),
      ComputableInPolyTime compile (encProd encBits encBits) encBits ∧
      ComputableInPolyTime T encUnary encUnary ∧
      (∀ ext : KilianExtractedTable (List Bool),
        1 * 2 ^ V.coins ext.stmt <
          2 * V.acceptCount ext.stmt (V.proofOfTable ext.stmt ext.table) →
        ∃ w, headTrueRel.IsWitness ext.stmt w) ∧
      (IsPPT (encKilianExtractedTable encBits) (kilianTableExtractor H V constantProver T) ∧
        ∃ ν₁ : ℕ → ℝ≥0, Negligible ν₁ ∧ ∀ n : ℕ,
          Game.succProbability (ProbComp.eval
            (kilianCoupledExtractFailGame H V constantProver T 1 2 n)) ≤
              ((n + 1 : ℕ) : ℝ≥0)⁻¹ + ν₁ n) ∧
      (IsPPT (encKilianExtractedTable encBits) (kilianTableExtractor H V altConstantProver T) ∧
        ∃ ν₂ : ℕ → ℝ≥0, Negligible ν₂ ∧ ∀ n : ℕ,
          Game.succProbability (ProbComp.eval
            (kilianCoupledExtractFailGame H V altConstantProver T 1 2 n)) ≤
              ((n + 1 : ℕ) : ℝ≥0)⁻¹ + ν₂ n) := by
  obtain ⟨V, compile, _, _, -, -, hcompile, -, hwit, hext⟩ :=
    hH.kilianTableExtraction_npRelation encBits headTrueRel
  obtain ⟨T, hT, hAll⟩ := hext id ComputableInPolyTime.id'
  exact ⟨V, compile, T, hcompile, hT, hwit,
    hAll constantProver isPPT_constantProver, hAll altConstantProver isPPT_altConstantProver⟩

-- Positive and boundary witness for per-key `P.answer` trial count (`kilianCollectRuns`):
-- at `n = 2, V.coins = 1, T = kilianRewindAttempts 0 2 1 1 = 6`, every supported run list has
-- length `2 ^ 1 * 2 * 6 = 24` (not `6`).
example :
    kilianRewindAttempts 0 2 1 1 = 6 ∧
    let cm : KilianCommitment (List Bool) :=
      { stmt := [true, false], root := [true, false], state := [] }
    let dist := ProbComp.eval (kilianCollectRuns toyVerifier constantProver
      (fun _ => kilianRewindAttempts 0 2 1 1) 2 cm)
    (∃ runs, runs ∈ dist.support) ∧
    ∀ runs ∈ dist.support, runs.length = 24 ∧ runs.length ≠ kilianRewindAttempts 0 2 1 1 := by
  refine ⟨by decide, PMF.support_nonempty _, fun runs hruns => ?_⟩
  have hlen := length_of_mem_support_kilianCollectRuns hruns
  have hval : 2 ^ toyVerifier.coins [true, false] * 2 * kilianRewindAttempts 0 2 1 1 = 24 := by
    decide
  rw [hval] at hlen
  exact ⟨hlen, by rw [hlen]; decide⟩

end CslibFrontierTests.Crypto.KilianExtraction

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.KilianKnowledge

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-- Key-returning hash used to exercise concrete deterministic raw-verifier checks. -/
def constHash (k _ : List Bool) : List Bool := k

theorem length_constHash (k x : List Bool) : (constHash k x).length = k.length := rfl

theorem polyTime_constHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => constHash p.1 p.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.fst encBits encBits

/-- A one-coin, one-query PCP verifier whose `queryTable` has 2 entries (`[1000, 5]`). -/
def toyVerifier : PCPVerifier (List Bool) where
  coins _ := 1
  queries := fun (_, ρ) => [if ρ.headD false then 5 else 1000]
  verdict := fun x => x.answers == [true]

theorem polyTime_toyVerifier : toyVerifier.PolyTime encBits where
  coins := by unfold toyVerifier; fun_prop
  queries := by unfold toyVerifier; fun_prop
  verdict := by unfold toyVerifier; fun_prop

/-- A strict PPT structured prover matching `KilianExtraction.constantProver`. -/
def constantProver : KilianProver (List Bool) where
  commit _ k := pure { stmt := [true, false], root := k, state := [] }
  answer _ _ ρs := pure (ρs.map fun _ => [])

theorem isPPT_constantProver : constantProver.IsPPT encBits where
  commit := by unfold constantProver; ppt
  answer := by unfold constantProver; ppt

/-- A strict PPT raw prover emitting empty raw second-stage bytes. -/
def rawConstantProver : KilianRawProver (List Bool) where
  commit _ k := pure { stmt := [true, false], rawRoot := k, state := [] }
  answer _ _ _ := pure []

theorem isPPT_rawConstantProver : rawConstantProver.IsPPT encBits where
  commit := by unfold rawConstantProver; ppt
  answer := by unfold rawConstantProver; ppt

/-- A second strict PPT raw prover claiming `[true]` (distinct from `rawConstantProver`). -/
def rawAltProver : KilianRawProver (List Bool) where
  commit _ k := pure { stmt := [true], rawRoot := k, state := [] }
  answer _ _ _ := pure []

theorem isPPT_rawAltProver : rawAltProver.IsPPT encBits where
  commit := by unfold rawAltProver; ppt
  answer := by unfold rawAltProver; ppt

/-- Non-trivial concrete NP relation: words starting with `true`, certificate `[true]`. -/
noncomputable def headTrueRel : NPRelation encBits where
  certLength := 1
  verifier := fun (x, w) => x.headD false && w.headD false
  computableInPolyTime_verifier := by fun_prop

theorem headTrueRel_witness : headTrueRel.IsWitness [true] [true] := by
  simp [headTrueRel, NPRelation.IsWitness]

-- Concrete bounded-prefix raw verification: honest wire bytes pass, oversized bytes reject.
example :
    let key : List Bool := [false, true]
    let x : List Bool := [true, false]
    let ch : KilianChallengeInput (List Bool) := ⟨key, x, [[false], [true]]⟩
    let root := kilianCommit constHash toyVerifier key x [true, true]
    let resp := kilianRespond constHash toyVerifier key x [true, true] [[false], [true]]
    let wire := encProd encBits encKilianResponse (root, resp)
    kilianVerifyRawBounded constHash toyVerifier ch wire = true ∧
    kilianVerifyRawBounded constHash toyVerifier ch (wire ++ List.replicate 500 true) = false ∧
    kilianVerifyRawBounded constHash toyVerifier ch (List.replicate 500 false) = false := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [kilianVerifyRawBounded_enc_eq_of_root_le constHash toyVerifier
      ⟨[false, true], [true, false], [[false], [true]]⟩ _ _
      (by simp [kilianCommit, length_merkleRoot, length_constHash])]
    decide
  · refine kilianVerifyRawBounded_eq_false_of_cap_lt constHash toyVerifier ?_
    rw [List.length_append, List.length_replicate]
    dsimp only
    have hlt :
        kilianRawProverCap toyVerifier [false, true] [true, false] [[false], [true]] < 500 := by
      decide
    omega
  · refine kilianVerifyRawBounded_eq_false_of_cap_lt constHash toyVerifier ?_
    rw [List.length_replicate]
    decide

-- Concrete compact-table coin-fraction check (`kilianTablePassesFrac`).
example :
    kilianTablePassesFrac toyVerifier 1 2
      { stmt := [true, false], root := [true], table := [true, true] } = true ∧
    kilianTablePassesFrac toyVerifier 1 2
      { stmt := [true, false], root := [true], table := [false, false] } = false := by
  decide

-- Prefix truncation invariance and equivalence on honest transcripts.
example (N : ℕ) :
    let key : List Bool := [false, true]
    let x : List Bool := [true, false]
    let ch : KilianChallengeInput (List Bool) := ⟨key, x, [[false], [true]]⟩
    let cap := kilianRawProverCap toyVerifier key x [[false], [true]]
    kilianVerifyRawBounded constHash toyVerifier ch (List.replicate N true) =
      kilianVerifyRawBounded constHash toyVerifier ch ((List.replicate N true).take (cap + 1)) :=
  kilianVerifyRawBounded_take_eq constHash toyVerifier _ _

-- Worst-case bounded-prefix raw-tape verifier machine for all unbounded `rawProver`.
example :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State)
      (tBound sBound : ℕ → ℕ),
      PolynomiallyBounded tBound ∧ PolynomiallyBounded sBound ∧
      ∀ (n : ℕ) (ch : KilianChallengeInput (List Bool)) (N : ℕ),
        ch.key.length ≤ n → ch.challenges.length ≤ n →
        (∀ ρ ∈ ch.challenges, ρ.length ≤ toyVerifier.coins ch.stmt) →
          tm.ComputesInTimeAndSpace
            (encProd (encKilianChallengeInput encBits) encBits (ch, List.replicate N true))
            (encBool (kilianVerifyRawBounded constHash toyVerifier ch (List.replicate N true)))
            (tBound (n + ch.stmt.length))
            (sBound (n + ch.stmt.length)) := by
  obtain ⟨k, State, hfin, tm, _, _, tBound, sBound, _, _, htB, hsB, _, hrun⟩ :=
    computableInTimeAndSpace_kilianVerifyRawBounded_of_params
      (H := constHash) (V := toyVerifier) (enc := encBits) (c := 1)
      polyTime_constHash length_constHash polyTime_toyVerifier fun _ => by simp [toyVerifier]
  exact ⟨k, State, hfin, tm, tBound, sBound, htB, hsB,
    fun n ch N hk hn hρs => hrun n ch (List.replicate N true) hk hn hρs⟩

-- Concrete poly-time fraction check and amplified strict-PPT extractor certificate.
example :
    ComputableInPolyTime (kilianTablePassesFrac toyVerifier 1 2)
      (encKilianExtractedTable encBits) encBool ∧
    IsPPT (encSilentOption (encKilianExtractedTable encBits))
      (fun n _ => kilianAmplifiedExtractor constHash toyVerifier constantProver
        (fun n => n * (n + 1)) (fun n => (n + 1) * n) 1 2 n) := by
  have hT : ComputableInPolyTime (fun n : ℕ => n * (n + 1)) encUnary encUnary := by fun_prop
  have hR : ComputableInPolyTime (fun n : ℕ => (n + 1) * n) encUnary encUnary := by fun_prop
  exact ⟨computableInPolyTime_kilianTablePassesFrac polyTime_toyVerifier
      (c := 1) (fun _ => by simp [toyVerifier]) 1 2,
    isPPT_kilianAmplifiedExtractor polyTime_constHash length_constHash polyTime_toyVerifier
      (c := 1) (fun _ => by simp [toyVerifier]) isPPT_constantProver hT hR 1 2⟩

-- Unified NP argument client on `headTrueRel`: one prover-independent coupled schedule `T_cpl`
-- and one prover-independent amplified pair `(T, R_rep)` apply uniformly to both
-- `rawConstantProver` and `rawAltProver`, with `(k, cm)` commitment provenance.
example {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    ∃ (V : PCPVerifier (List Bool)) (compile : List Bool × List Bool → List Bool)
      (T_cpl T R_rep : ℕ → ℕ),
      ComputableInPolyTime compile (encProd encBits encBits) encBits ∧
      (∀ n, ProbComp.eval (kilianHonestRawBoundedGame H V [true] (compile ([true], [true])) n) =
        PMF.pure true) ∧
      KilianRawSound H V encBits headTrueRel.language ∧
      ComputableInPolyTime T_cpl encUnary encUnary ∧
      ComputableInPolyTime T encUnary encUnary ∧
      ComputableInPolyTime R_rep encUnary encUnary ∧
      (∀ P ∈ ([rawConstantProver, rawAltProver] : List (KilianRawProver (List Bool))),
        (∃ ν_cpl : ℕ → ℝ≥0, Negligible ν_cpl ∧ ∀ n : ℕ,
          Game.succProbability (ProbComp.eval
            (kilianRawCoupledExtractFailGame H V P T_cpl 1 2 n)) ≤
              ((n + 1 : ℕ) : ℝ≥0)⁻¹ + ν_cpl n) ∧
        IsPPT (encSilentOption (encKilianExtractedTable encBits))
          (fun n _ => kilianAmplifiedExtractor H V P.toKilianProver T R_rep 1 2 n) ∧
        (∀ (n : ℕ) (ext : KilianExtractedTable (List Bool)),
          some ext ∈ (ProbComp.eval
            (kilianAmplifiedExtractor H V P.toKilianProver T R_rep 1 2 n)).support →
            (∃ w, headTrueRel.IsWitness ext.stmt w) ∧
            ∃ k : List Bool, k.length = n ∧
              ∃ cm ∈ (ProbComp.eval (P.commit n k)).support,
                ext.stmt = cm.stmt ∧ ext.root = cm.rawRoot) ∧
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ n : ℕ,
            ((n + 1 : ℕ) : ℝ≥0)⁻¹ + ((n + 1 : ℕ) : ℝ≥0)⁻¹ + ν n ≤
              Game.succProbability (ProbComp.eval (kilianRawAcceptGame H V P n)) →
            1 - (Game.succProbability (ProbComp.eval
              (kilianAmplifiedExtractionGame H V P.toKilianProver T R_rep 1 2 n)) : ℝ) ≤
              (1 / 2 : ℝ) ^ n) := by
  obtain ⟨V, compile, _, _, -, -, -, hcompile, -, -, -, -, hhonest, -, -, -, hrawSound, -,
    -, hrawCpl, -, hrawExt⟩ :=
    exists_kilianSuccinctTableExtractionArgument_of_npRelation hH encBits headTrueRel
  obtain ⟨T_cpl, hTcpl, hAllCpl⟩ := hrawCpl id ComputableInPolyTime.id'
  obtain ⟨T, R_rep, hT, hR, hAllAmp⟩ :=
    hrawExt id id ComputableInPolyTime.id' ComputableInPolyTime.id'
  refine ⟨V, compile, T_cpl, T, R_rep, hcompile,
    fun n => (hhonest [true] [true] headTrueRel_witness n).1, hrawSound, hTcpl, hT, hR,
    fun P hPmem => ?_⟩
  have hP : P.IsPPT encBits := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hPmem
    rcases hPmem with rfl | rfl
    · exact isPPT_rawConstantProver
    · exact isPPT_rawAltProver
  obtain ⟨-, ν_cpl, hνc, hcpl⟩ := hAllCpl P hP
  obtain ⟨hExt, hsupp, ν, hν, hamp⟩ := hAllAmp P hP
  exact ⟨⟨ν_cpl, hνc, hcpl⟩, hExt, fun n ext hex => (hsupp n ext hex).2, ν, hν, hamp⟩

/-- Mixed-statement 1-coin verifier: on `xEasy = [false]` accepts the constant-`true` table;
on `xHard = [true]` echoes the coin bit so no fixed table passes more than `1 / 2` of coins. -/
private def mixedVerifier : PCPVerifier (List Bool) where
  coins _ := 1
  queries _ := [0]
  verdict := fun y =>
    if y.input.headD false then y.answers == [y.random.headD false] else y.answers == [true]

/-- Mixed prover picking `xEasy = [false]` or `xHard = [true]` uniformly, answering honestly on
`xEasy` and echoing the challenge coin (under `constHash`) on `xHard`. -/
private noncomputable def mixedCheatProver : KilianProver (List Bool) where
  commit _ k := do
    let b ← ProbComp.uniform Bool
    pure { stmt := [b], root := k, state := b :: k }
  answer _ st ρs :=
    if st.headD false then pure (ρs.map fun ρ => [⟨ρ.headD false, [st.tail]⟩])
    else pure (ρs.map fun _ => [⟨true, [st.tail]⟩])

/-- Honest mixed prover picking `xEasy = [false]` or `xHard = [true]` uniformly and responding
honestly for the all-`true` witness table of `toyVerifier` under `constHash`. -/
private noncomputable def mixedHonestProver : KilianProver (List Bool) where
  commit _ k := do
    let b ← ProbComp.uniform Bool
    pure { stmt := [b], root := k, state := k }
  answer _ k ρs := pure (ρs.map fun _ => [⟨true, [k]⟩])

private theorem eval_kilianPlantedRun_one (V : PCPVerifier (List Bool))
    (P : KilianProver (List Bool)) (cm : KilianCommitment (List Bool)) (ρ₀ : List Bool) :
    ProbComp.eval (kilianPlantedRun V P 1 cm ρ₀ 0) =
      (ProbComp.eval (P.answer 1 cm.state [ρ₀])).map fun resp =>
        { challenges := [ρ₀], response := resp } := by
  have h1 : ∀ ρ : List Bool, [ρ].set 0 ρ₀ = [ρ₀] := fun _ => rfl
  simp only [kilianPlantedRun, kilianChallenges, OracleComp.replicate, List.replicate_one,
    List.mapM_cons, List.mapM_nil, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, PMF.map, h1, PMF.bind_const]
  rfl

private theorem eval_kilianCollectRuns_one_pure (V : PCPVerifier (List Bool))
    (P : KilianProver (List Bool)) (cm : KilianCommitment (List Bool))
    (hcoins : V.coins cm.stmt = 1) (f : List Bool → KilianResponse)
    (hans : ∀ ρ₀, ProbComp.eval (P.answer 1 cm.state [ρ₀]) = PMF.pure (f ρ₀)) :
    ProbComp.eval (kilianCollectRuns V P (fun _ => 1) 1 cm) =
      PMF.pure
        [ { challenges := [[false]], response := f [false] },
          { challenges := [[true]], response := f [true] } ] := by
  have henum : BitString.enumList (V.coins cm.stmt) = [[false], [true]] := by
    rw [hcoins]; decide
  simp only [kilianCollectRuns, henum, List.range_one, List.replicate_one, List.mapM_cons,
    List.mapM_nil, OracleComp.replicate, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_kilianPlantedRun_one, hans, PMF.pure_map, PMF.pure_bind, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.cons_append, List.nil_append]

private theorem mixedVerifier_not_passes_hard (r t : List Bool) :
    kilianTablePassesFrac mixedVerifier 1 2 { stmt := [true], root := r, table := t } = false := by
  have henum : BitString.enumList 1 = [[false], [true]] := by decide
  have hpos : kilianPosition mixedVerifier [true] 0 = 0 := by decide
  rw [kilianTablePassesFrac]
  simp only [decide_eq_false_iff_not, not_lt, show mixedVerifier.coins [true] = 1 from rfl,
    show ∀ ρ, mixedVerifier.queries ([true], ρ) = [0] from fun _ => rfl, henum, List.map_cons,
    List.map_nil, hpos, List.countP_cons, List.countP_nil, List.length_cons, List.length_nil]
  cases h0 : t.getD 0 false <;> decide

private theorem mixedVerifier_easy_passes {k : List Bool} (hk : k.length = 1) :
    kilianTablePassesFrac mixedVerifier 1 2
      { stmt := [false], root := k,
        table := kilianExtractTableFromRuns constHash mixedVerifier k [false] k
          [ { challenges := [[false]], response := [[⟨true, [k]⟩]] },
            { challenges := [[true]], response := [[⟨true, [k]⟩]] } ] } = true := by
  rcases k with _ | ⟨kb, _ | _⟩
  · simp at hk
  · cases kb <;> decide
  · simp at hk

private theorem toyVerifier_allTrue_passes {k : List Bool} (hk : k.length = 1) (b : Bool) :
    kilianTablePassesFrac toyVerifier 1 2
      { stmt := [b], root := k,
        table := kilianExtractTableFromRuns constHash toyVerifier k [b] k
          [ { challenges := [[false]], response := [[⟨true, [k]⟩]] },
            { challenges := [[true]], response := [[⟨true, [k]⟩]] } ] } = true := by
  obtain ⟨kb, rfl⟩ := List.length_eq_one_iff.mp hk
  cases kb <;> cases b <;> decide

private theorem mixedVerifier_hard_verify {k ρ : List Bool} (hk : k.length = 1)
    (hρ : ρ.length = 1) :
    kilianVerify constHash mixedVerifier k [true] k [ρ] [[⟨ρ.headD false, [k]⟩]] = true := by
  obtain ⟨kb, rfl⟩ := List.length_eq_one_iff.mp hk
  obtain ⟨rb, rfl⟩ := List.length_eq_one_iff.mp hρ
  cases kb <;> cases rb <;> decide

-- Mixed-statement positive coupled extraction witness: `mixedHonestProver` commits to both
-- `[false]` and `[true]` in support, and `kilianCoupledExtractFailGame` fails with
-- probability `0` (extraction succeeds on both statements under `toyVerifier`).
example :
    (∃ cm ∈ (ProbComp.eval (mixedHonestProver.commit 1 [true])).support, cm.stmt = [false]) ∧
    (∃ cm ∈ (ProbComp.eval (mixedHonestProver.commit 1 [true])).support, cm.stmt = [true]) ∧
    ProbComp.eval (kilianCoupledExtractFailGame constHash toyVerifier mixedHonestProver
      (fun _ => 1) 1 2 1) true = 0 := by
  have hsupp : ∀ b : Bool,
      ({ stmt := [b], root := [true], state := [true] } : KilianCommitment (List Bool)) ∈
        (ProbComp.eval (mixedHonestProver.commit 1 [true])).support := fun b => by
    simp only [mixedHonestProver, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, true_and]
    exact ⟨b, by simp⟩
  refine ⟨⟨_, hsupp false, rfl⟩, ⟨_, hsupp true, rfl⟩, ?_⟩
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  supp_cases hmem [kilianCoupledExtractFailGame, BitString.sampleList]
    with ⟨k, hk, cm, hcm, ρs, _, resp, _, runs, hruns, htrue⟩
  rcases hk with ⟨a, rfl⟩
  supp_cases hcm [mixedHonestProver] with ⟨b, _, rfl⟩
  rw [eval_kilianCollectRuns_one_pure toyVerifier mixedHonestProver _ rfl
    (fun _ => [[⟨true, [[a]]⟩]]) (fun _ => by simp [mixedHonestProver]),
    PMF.mem_support_pure_iff] at hruns
  subst hruns
  have hp := (kilianTablePassesFrac_eq_true_iff toyVerifier 1 2 _).mp
    (toyVerifier_allTrue_passes (k := [a]) rfl b)
  dsimp only at hp htrue
  simp only [hp, decide_true, Bool.not_true, Bool.and_false] at htrue
  exact Bool.noConfusion htrue

private theorem eval_kilianCoupledExtractFailGame_mixedCheat :
    ProbComp.eval (kilianCoupledExtractFailGame constHash mixedVerifier mixedCheatProver
      (fun _ => 1) 1 2 1) = PMF.uniformOfFintype Bool := by
  have hc : ∀ k ∈ (ProbComp.eval (BitString.sampleList 1)).support,
      (ProbComp.eval (mixedCheatProver.commit 1 k)).bind (fun cm =>
        (ProbComp.eval (kilianChallenges mixedVerifier 1 cm.stmt)).bind fun ρs =>
          (ProbComp.eval (mixedCheatProver.answer 1 cm.state ρs)).bind fun resp =>
            (ProbComp.eval (kilianCollectRuns mixedVerifier mixedCheatProver (fun _ => 1) 1
              cm)).bind fun runs =>
                PMF.pure (kilianVerify constHash mixedVerifier k cm.stmt cm.root ρs resp &&
                  !decide (1 * 2 ^ mixedVerifier.coins cm.stmt < 2 * mixedVerifier.acceptCount
                    cm.stmt (mixedVerifier.proofOfTable cm.stmt
                      (kilianExtractTableFromRuns constHash mixedVerifier k cm.stmt cm.root
                        runs))))) = PMF.uniformOfFintype Bool := by
    intro k hk
    have hkl : k.length = 1 := BitString.length_of_mem_support_uniformList (by simpa using hk)
    rw [show mixedCheatProver.commit 1 k = (do
          let b ← ProbComp.uniform Bool
          pure { stmt := [b], root := k, state := b :: k }) from rfl]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    conv_rhs => rw [← PMF.bind_pure (PMF.uniformOfFintype Bool)]
    refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    cases b with
    | false =>
      have hp := (kilianTablePassesFrac_eq_true_iff mixedVerifier 1 2 _).mp
        (mixedVerifier_easy_passes hkl)
      dsimp only at hp
      have hcol := eval_kilianCollectRuns_one_pure mixedVerifier mixedCheatProver
        { stmt := [false], root := k, state := false :: k } rfl
        (fun _ => [[⟨true, [k]⟩]]) (fun _ => by simp [mixedCheatProver])
      simp only [hcol, PMF.pure_bind, hp, decide_true, Bool.not_true, Bool.and_false,
        PMF.bind_const]
    | true =>
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ρs hρs => ?_).trans
        (PMF.bind_const _ _)
      simp only [kilianChallenges, ProbComp.mem_support_replicate_iff] at hρs
      obtain ⟨ρ, rfl⟩ := List.length_eq_one_iff.mp hρs.1
      have hρl : ρ.length = 1 :=
        BitString.length_of_mem_support_uniformList
          (by simpa [mixedVerifier] using hρs.2 ρ List.mem_cons_self)
      have hv := mixedVerifier_hard_verify hkl hρl
      rw [show mixedCheatProver.answer 1 (true :: k) [ρ] =
        pure [[⟨ρ.headD false, [k]⟩]] from rfl]
      simp only [ProbComp.eval_pure, PMF.pure_bind]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun runs _ => ?_).trans
        (PMF.bind_const _ _)
      have hnp : ¬ (1 * 2 ^ mixedVerifier.coins [true] < 2 * mixedVerifier.acceptCount [true]
          (mixedVerifier.proofOfTable [true]
            (kilianExtractTableFromRuns constHash mixedVerifier k [true] k runs))) := by
        rw [← kilianTablePassesFrac_eq_true_iff (ext := ⟨[true], k, _⟩)]
        simp [mixedVerifier_not_passes_hard]
      simp only [hv, hnp, decide_false, Bool.not_false, Bool.and_self]
  rw [kilianCoupledExtractFailGame]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool) hc).trans
    (PMF.bind_const _ _)

private theorem eval_kilianExtractionFracGame_mixedCheat :
    ProbComp.eval (kilianExtractionFracGame constHash mixedVerifier mixedCheatProver
      (fun _ => 1) 1 2 1) = PMF.uniformOfFintype Bool := by
  have hnot : (PMF.uniformOfFintype Bool).map Bool.not = PMF.uniformOfFintype Bool := by
    ext b; cases b <;> simp [PMF.map_apply, PMF.uniformOfFintype_apply]
  have hc : ∀ k ∈ (ProbComp.eval (BitString.sampleList 1)).support,
      (ProbComp.eval (mixedCheatProver.commit 1 k)).bind (fun cm =>
        (ProbComp.eval (kilianCollectRuns mixedVerifier mixedCheatProver (fun _ => 1) 1
          cm)).bind fun runs =>
            PMF.pure (decide (1 * 2 ^ mixedVerifier.coins cm.stmt < 2 * mixedVerifier.acceptCount
              cm.stmt (mixedVerifier.proofOfTable cm.stmt
                (kilianExtractTableFromRuns constHash mixedVerifier k cm.stmt cm.root
                  runs))))) = PMF.uniformOfFintype Bool := by
    intro k hk
    have hkl : k.length = 1 := BitString.length_of_mem_support_uniformList (by simpa using hk)
    rw [← hnot, PMF.map, show mixedCheatProver.commit 1 k = (do
          let b ← ProbComp.uniform Bool
          pure { stmt := [b], root := k, state := b :: k }) from rfl]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    cases b with
    | false =>
      have hp := (kilianTablePassesFrac_eq_true_iff mixedVerifier 1 2 _).mp
        (mixedVerifier_easy_passes hkl)
      dsimp only at hp
      have hcol := eval_kilianCollectRuns_one_pure mixedVerifier mixedCheatProver
        { stmt := [false], root := k, state := false :: k } rfl
        (fun _ => [[⟨true, [k]⟩]]) (fun _ => by simp [mixedCheatProver])
      simp only [Function.comp_apply, Bool.not_false, hcol, PMF.pure_bind, hp, decide_true]
    | true =>
      simp only [Function.comp_apply, Bool.not_true]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun runs _ => ?_).trans
        (PMF.bind_const _ _)
      have hnp : ¬ (1 * 2 ^ mixedVerifier.coins [true] < 2 * mixedVerifier.acceptCount [true]
          (mixedVerifier.proofOfTable [true]
            (kilianExtractTableFromRuns constHash mixedVerifier k [true] k runs))) := by
        rw [← kilianTablePassesFrac_eq_true_iff (ext := ⟨[true], k, _⟩)]
        simp [mixedVerifier_not_passes_hard]
      simp only [hnp, decide_false]
  rw [kilianExtractionFracGame]
  simp only [kilianTableExtractor, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool) hc).trans
    (PMF.bind_const _ _)

-- Mixed-statement negative/boundary witness: on `mixedVerifier` + `mixedCheatProver`,
-- (1) `kilianCoupledExtractFailGame` catches the unextractable `xHard = [true]` branch with
-- probability `1 / 2` (non-zero), whereas
-- (2) `kilianAmplifiedExtractor` resamples `(k, cm)` and emits ONLY `xEasy = [false]` (never
-- `xHard = [true]`) across every supported output, succeeding with probability `3 / 4` in 2 rounds.
example :
    ProbComp.eval (kilianCoupledExtractFailGame constHash mixedVerifier mixedCheatProver
      (fun _ => 1) 1 2 1) true = 1 / 2 ∧
    (∀ ext : KilianExtractedTable (List Bool),
      some ext ∈ (ProbComp.eval (kilianAmplifiedExtractor constHash mixedVerifier mixedCheatProver
        (fun _ => 1) (fun _ => 2) 1 2 1)).support →
        ext.stmt = [false] ∧ ext.stmt ≠ [true]) ∧
    (Game.succProbability (ProbComp.eval (kilianAmplifiedExtractionGame constHash mixedVerifier
      mixedCheatProver (fun _ => 1) (fun _ => 2) 1 2 1)) : ℝ) = 3 / 4 := by
  refine ⟨by rw [eval_kilianCoupledExtractFailGame_mixedCheat]; simp [PMF.uniformOfFintype_apply],
    fun ext hex => ?_, ?_⟩
  · have hpass := mem_support_kilianAmplifiedExtractor_passes hex
    obtain ⟨k, _, cm, hcm, hstmt, -⟩ := mem_support_kilianAmplifiedExtractor_provenance hex
    supp_cases hcm [mixedCheatProver] with ⟨b, _, rfl⟩
    dsimp only at hstmt
    cases b with
    | false => exact ⟨hstmt, by rw [hstmt]; decide⟩
    | true =>
      rcases ext with ⟨stmt, root, table⟩
      dsimp only at hstmt hpass
      subst hstmt
      have hbad := mixedVerifier_not_passes_hard root table
      simp [hbad] at hpass
  · have hamp := failProbability_kilianAmplifiedExtractionGame constHash mixedVerifier
      mixedCheatProver (fun _ => 1) (fun _ => 2) 1 2 1
    have hfrac : (Game.succProbability (ProbComp.eval (kilianExtractionFracGame constHash
        mixedVerifier mixedCheatProver (fun _ => 1) 1 2 1)) : ℝ) = 1 / 2 := by
      rw [Game.succProbability, eval_kilianExtractionFracGame_mixedCheat,
        PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_inv]
      norm_num
    rw [hfrac] at hamp
    linarith

/-- Raw cheating prover committing to `xHard = [true]` and returning the encoded coin-echoing
response under `constHash`, passing `kilianVerifyRawBounded` while no fixed table passes more
than `1 / 2` of coins for `mixedVerifier`. -/
private def rawHardCheatProver : KilianRawProver (List Bool) where
  commit _ k := pure { stmt := [true], rawRoot := k, state := k }
  answer _ k ρs := pure (encKilianResponse (ρs.map fun ρ => [⟨ρ.headD false, [k]⟩]))

/-- Honest raw prover picking `[false]` or `[true]` uniformly and returning the encoded all-`true`
response for `toyVerifier` under `constHash`, matching `mixedHonestProver`. -/
private noncomputable def rawMixedHonestProver : KilianRawProver (List Bool) where
  commit _ k := do
    let b ← ProbComp.uniform Bool
    pure { stmt := [b], rawRoot := k, state := k }
  answer _ k ρs := pure (encKilianResponse (ρs.map fun _ => [⟨true, [k]⟩]))

-- Concrete raw coupled extraction witnesses for `kilianRawCoupledExtractFailGame`:
-- (1) cheating witness: `rawHardCheatProver` passes `kilianVerifyRawBounded` (including
-- `encProd encBits encBits` framing and `kilianRawProverCap`) on `xHard = [true]` while
-- extraction always fails, achieving probability `1`;
-- (2) valid witness: `rawMixedHonestProver` succeeds on both statements under `toyVerifier`,
-- achieving probability `0` via `succProbability_kilianRawCoupledExtractFailGame_le`.
example :
    ProbComp.eval (kilianRawCoupledExtractFailGame constHash mixedVerifier rawHardCheatProver
      (fun _ => 1) 1 2 1) true = 1 ∧
    ProbComp.eval (kilianRawCoupledExtractFailGame constHash toyVerifier rawMixedHonestProver
      (fun _ => 1) 1 2 1) true = 0 := by
  refine ⟨?_, ?_⟩
  · have hcheat : ProbComp.eval (kilianRawCoupledExtractFailGame constHash mixedVerifier
        rawHardCheatProver (fun _ => 1) 1 2 1) = PMF.pure true := by
      rw [kilianRawCoupledExtractFailGame]
      simp only [rawHardCheatProver, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun k hk => ?_).trans
        (PMF.bind_const _ _)
      have hkl : k.length = 1 := BitString.length_of_mem_support_uniformList (by simpa using hk)
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ρs hρs => ?_).trans
        (PMF.bind_const _ _)
      simp only [kilianChallenges, ProbComp.mem_support_replicate_iff] at hρs
      obtain ⟨ρ, rfl⟩ := List.length_eq_one_iff.mp hρs.1
      have hρl : ρ.length = 1 :=
        BitString.length_of_mem_support_uniformList
          (by simpa [mixedVerifier] using hρs.2 ρ List.mem_cons_self)
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun runs _ => ?_).trans
        (PMF.bind_const _ _)
      have hraw : encProd encBits encBits (k, encKilianResponse [[⟨ρ.headD false, [k]⟩]]) =
          encProd encBits encKilianResponse (k, [[⟨ρ.headD false, [k]⟩]]) := rfl
      have hv : kilianVerifyRawBounded constHash mixedVerifier ⟨k, [true], [ρ]⟩
          (encProd encBits encBits (k, encKilianResponse [[⟨ρ.headD false, [k]⟩]])) = true := by
        rw [hraw, kilianVerifyRawBounded_enc_eq_of_root_le constHash mixedVerifier ⟨k, [true], [ρ]⟩
          k [[⟨ρ.headD false, [k]⟩]] le_rfl]
        exact mixedVerifier_hard_verify hkl hρl
      have hnp : ¬ (1 * 2 ^ mixedVerifier.coins [true] < 2 * mixedVerifier.acceptCount [true]
          (mixedVerifier.proofOfTable [true]
            (kilianExtractTableFromRuns constHash mixedVerifier k [true] k runs))) := by
        rw [← kilianTablePassesFrac_eq_true_iff (ext := ⟨[true], k, _⟩)]
        simp only [mixedVerifier_not_passes_hard, Bool.false_eq_true, not_false_eq_true]
      simp only [List.map_cons, List.map_nil, hv, hnp, decide_false, Bool.not_false, Bool.and_self]
    rw [hcheat, PMF.pure_apply_self]
  · have hstr : ProbComp.eval (kilianCoupledExtractFailGame constHash toyVerifier
        rawMixedHonestProver.toKilianProver (fun _ => 1) 1 2 1) true = 0 := by
      rw [PMF.apply_eq_zero_iff]
      intro hmem
      supp_cases hmem [kilianCoupledExtractFailGame, BitString.sampleList]
        with ⟨k, hk, cm, hcm, ρs, _, resp, _, runs, hruns, htrue⟩
      rcases hk with ⟨a, rfl⟩
      supp_cases hcm [KilianRawProver.toKilianProver, rawMixedHonestProver] with ⟨cm₀, hcm₀, rfl⟩
      rcases hcm₀ with ⟨b, rfl⟩
      rw [eval_kilianCollectRuns_one_pure toyVerifier rawMixedHonestProver.toKilianProver _ rfl
        (fun _ => [[⟨true, [[a]]⟩]])
        (fun _ => by
          simp only [KilianRawProver.toKilianProver, rawMixedHonestProver, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.pure_bind, kilianResponseDecoder.decode_enc, List.map_cons,
            List.map_nil]),
        PMF.mem_support_pure_iff] at hruns
      subst hruns
      have hp := (kilianTablePassesFrac_eq_true_iff toyVerifier 1 2 _).mp
        (toyVerifier_allTrue_passes (k := [a]) rfl b)
      dsimp only at hp htrue
      simp only [hp, decide_true, Bool.not_true, Bool.and_false] at htrue
      exact Bool.noConfusion htrue
    have hle := succProbability_kilianRawCoupledExtractFailGame_le constHash toyVerifier
      rawMixedHonestProver (fun _ => 1) 1 2 1
    simp only [Game.succProbability, hstr, ENNReal.toNNReal_zero, nonpos_iff_eq_zero,
      ENNReal.toNNReal_eq_zero_iff, PMF.apply_ne_top, or_false] at hle
    exact hle

end CslibFrontierTests.Crypto.KilianKnowledge

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.KilianNP

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Logic.PL Cslib.Probability
open Turing.MultiTapeTM

/-- Key-returning hash used solely to exercise the deterministic verifier runtime bounds. -/
def constHash (k _ : List Bool) : List Bool := k

theorem length_constHash (k x : List Bool) : (constHash k x).length = k.length := rfl

theorem polyTime_constHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => constHash p.1 p.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.fst encBits encBits

/-- A one-coin, one-query PCP verifier matching `KilianSuccinct.toyVerifier`. -/
def toyVerifier : PCPVerifier (List Bool) where
  coins _ := 1
  queries := fun (_, ρ) => [if ρ.headD false then 5 else 1000]
  verdict := fun x => x.answers == [true]

theorem polyTime_toyVerifier : toyVerifier.PolyTime encBits where
  coins := by unfold toyVerifier; fun_prop
  queries := by unfold toyVerifier; fun_prop
  verdict := by unfold toyVerifier; fun_prop

-- Concrete instantiation of `computableInTimeAndSpace_kilianVerify_honest_le` evaluated at an
-- accepted honest transcript (`[true, false]`, key `[false, true]`, witness table `[true, true]`).
example :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State)
      (tHonest sHonest : ℕ → ℕ),
      PolynomiallyBounded tHonest ∧ PolynomiallyBounded sHonest ∧
      let key : List Bool := [false, true]
      let x : List Bool := [true, false]
      let ρs : List (List Bool) := [[false], [true]]
      let view : KilianView (List Bool) :=
        { key := key, stmt := x, root := kilianCommit constHash toyVerifier key x [true, true],
          challenges := ρs,
          response := kilianRespond constHash toyVerifier key x [true, true] ρs }
      tm.ComputesInTimeAndSpace (encKilianView encBits view) (encBool true)
        (tHonest (2 + (encBits x).length)) (sHonest (2 + (encBits x).length)) := by
  obtain ⟨k, State, hfin, tm, t, s, tHonest, sHonest, _, _, htH, hsH, _, hrun⟩ :=
    computableInTimeAndSpace_kilianVerify_honest_le (H := constHash) (V := toyVerifier)
      polyTime_constHash length_constHash polyTime_toyVerifier
      (c := 1) (q := 1) (fun _ => by simp [toyVerifier]) (fun _ _ _ => by simp [toyVerifier])
  have hvis := hrun 2 [false, true] [true, false] [true, true] [[false], [true]]
    rfl rfl (by decide)
  have hacc :
      kilianVerify constHash toyVerifier [false, true] [true, false]
        (kilianCommit constHash toyVerifier [false, true] [true, false] [true, true])
        [[false], [true]]
        (kilianRespond constHash toyVerifier [false, true] [true, false] [true, true]
          [[false], [true]]) = true := by
    decide
  refine ⟨k, State, hfin, tm, tHonest, sHonest, htH, hsH, ?_⟩
  simpa only [hacc] using hvis.2.2

/-- A strict PPT prover matching `KilianSoundness.constantProver`. -/
def constantProver : KilianProver (List Bool) where
  commit _ k := pure { stmt := [true, false], root := k, state := [] }
  answer _ _ ρs := pure (ρs.map fun _ => [])

theorem isPPT_constantProver : constantProver.IsPPT encBits where
  commit := by unfold constantProver; ppt
  answer := by unfold constantProver; ppt

/-- A strict PPT honest prover committing to `[true, false]` under `constHash` and `toyVerifier`
with witness table `[true, true]` (storing `key` in `state`). -/
def honestProver : KilianProver (List Bool) where
  commit _ k := pure { stmt := [true, false], root := k, state := k }
  answer _ k ρs := pure (ρs.map fun _ => [⟨true, [k]⟩])

theorem isPPT_honestProver : honestProver.IsPPT encBits where
  commit := by unfold honestProver; ppt
  answer := by unfold honestProver; ppt

-- Concrete instantiation of `computableInTimeAndSpace_kilianVerify_of_isPPT`: one
-- prover-independent `MultiTapeTM` computes `kilianVerify` on (1) an accepting `honestProver`
-- transcript (`true`, positive witness), (2) a rejecting `constantProver` transcript at `n = 2`
-- (`false`, negative witness), and (3) an off-support `KilianView` (`false`).
example :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State)
      (t s tHon sHon tConst sConst : ℕ → ℕ),
      PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      PolynomiallyBounded tHon ∧ PolynomiallyBounded sHon ∧
      PolynomiallyBounded tConst ∧ PolynomiallyBounded sConst ∧
      let key : List Bool := [false, true]
      let ρs : List (List Bool) := [[false], [true]]
      let honView : KilianView (List Bool) :=
        { key := key, stmt := [true, false], root := key,
          challenges := ρs, response := [[⟨true, [key]⟩], [⟨true, [key]⟩]] }
      let constView : KilianView (List Bool) :=
        { key := key, stmt := [true, false], root := key,
          challenges := ρs, response := [[], []] }
      let offView : KilianView (List Bool) :=
        { key := [true], stmt := [false], root := [false],
          challenges := [[true]], response := [[⟨true, [[true]]⟩]] }
      tm.ComputesInTimeAndSpace (encKilianView encBits honView) (encBool true)
        (tHon 2) (sHon 2) ∧
      tm.ComputesInTimeAndSpace (encKilianView encBits constView) (encBool false)
        (tConst 2) (sConst 2) ∧
      tm.ComputesInTimeAndSpace (encKilianView encBits offView) (encBool false)
        (t (encKilianView encBits offView).length)
        (s (encKilianView encBits offView).length) := by
  obtain ⟨k, State, hfin, tm, t, s, ht, hs, hglobal, hAll⟩ :=
    computableInTimeAndSpace_kilianVerify_of_isPPT (H := constHash) (V := toyVerifier)
      polyTime_constHash length_constHash polyTime_toyVerifier
      (c := 1) (fun _ => by simp [toyVerifier])
  obtain ⟨tHon, sHon, htH, hsH, hHon⟩ := hAll honestProver isPPT_honestProver
  obtain ⟨tConst, sConst, htC, hsC, hConst⟩ := hAll constantProver isPPT_constantProver
  have hρs : [[false], [true]] ∈
      (ProbComp.eval (kilianChallenges toyVerifier 2 [true, false])).support := by
    rw [kilianChallenges, ProbComp.mem_support_replicate_iff]
    refine ⟨rfl, fun ρ hρ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl <;>
      simp [BitString.sampleList, toyVerifier, ProbComp.eval_map]
  have h1 := (hHon 2 [false, true] rfl
    { stmt := [true, false], root := [false, true], state := [false, true] }
    (by simp [honestProver]) _ hρs [[⟨true, [[false, true]]⟩], [⟨true, [[false, true]]⟩]]
    (by simp [honestProver])).2.2
  have h2 := (hConst 2 [false, true] rfl
    { stmt := [true, false], root := [false, true], state := [] }
    (by simp [constantProver]) _ hρs [[], []] (by simp [constantProver])).2.2
  let offV : KilianView (List Bool) :=
    { key := [true], stmt := [false], root := [false],
      challenges := [[true]], response := [[⟨true, [[true]]⟩]] }
  have h3 := hglobal offV
  have hv1 : kilianVerify constHash toyVerifier [false, true] [true, false] [false, true]
      [[false], [true]] [[⟨true, [[false, true]]⟩], [⟨true, [[false, true]]⟩]] = true := by decide
  have hv2 : kilianVerify constHash toyVerifier [false, true] [true, false] [false, true]
      [[false], [true]] [[], []] = false := by decide
  have hv3 : kilianVerify constHash toyVerifier [true] [false] [false]
      [[true]] [[⟨true, [[true]]⟩]] = false := by decide
  exact ⟨k, State, hfin, tm, t, s, tHon, sHon, tConst, sConst, ht, hs, htH, hsH, htC, hsC,
    by simpa only [hv1] using h1, by simpa only [hv2] using h2,
    by simpa only [offV, hv3] using h3⟩

/-- Non-trivial concrete NP relation: words starting with `true`, certificate `[true]`. -/
noncomputable def headTrueRel : NPRelation encBits where
  certLength := 1
  verifier := fun (x, w) => x.headD false && w.headD false
  computableInPolyTime_verifier := by fun_prop

theorem headTrueRel_witness : headTrueRel.IsWitness [true] [true] := by
  simp [headTrueRel, NPRelation.IsWitness]

theorem headTrueRel_not_mem_false : [false] ∉ headTrueRel.language := by
  rintro ⟨w, _, hver⟩
  simp [headTrueRel] at hver

-- Non-vacuous `exists_kilianArgument_of_npRelation` client for any collision-resistant hash family.
example {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    ∃ (V : PCPVerifier (List Bool)) (compile : List Bool × List Bool → List Bool),
      V.PolyTime encBits ∧
      ComputableInPolyTime compile (encProd encBits encBits) encBits ∧
      ComputableInPolyTime
        (fun p : List Bool × List Bool × List Bool =>
          let (key, state) := p
          let (x, w) := state
          kilianCommit H V key x (compile (x, w)))
        (encProd encBits (encProd encBits encBits)) encBits ∧
      (∀ n, ProbComp.eval (kilianHonestGame H V [true] (compile ([true], [true])) n) =
        PMF.pure true) ∧
      KilianSound H V encBits headTrueRel.language ∧
      (∀ table, V.tableVerifier ([false], table) = false) ∧
      (∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State)
        (tHonest sHonest : ℕ → ℕ),
        PolynomiallyBounded tHonest ∧ PolynomiallyBounded sHonest ∧
        ∀ (n : ℕ) (key : List Bool) (ρs : List (List Bool)),
          key.length = n → ρs.length = n → (∀ ρ ∈ ρs, ρ.length = V.coins [true]) →
            let view : KilianView (List Bool) :=
              { key := key, stmt := [true],
                root := kilianCommit H V key [true] (compile ([true], [true])),
                challenges := ρs,
                response := kilianRespond H V key [true] (compile ([true], [true])) ρs }
            tm.ComputesInTimeAndSpace (encKilianView encBits view) (encBool true)
              (tHonest (n + (encBits [true]).length)) (sHonest (n + (encBits [true]).length))) := by
  obtain ⟨V, compile, _, _, hV, _, _, hcompile, hcommit, -, hmem, hacc, hcomplete, hsound, -,
    k, State, hfin, tm, t, s, tHonest, sHonest, _, _, htH, hsH, _, hverify⟩ :=
    exists_kilianArgument_of_npRelation hH headTrueRel
  refine ⟨V, compile, hV, hcompile, hcommit, hcomplete [true] [true] headTrueRel_witness, hsound,
    fun table => ?_, k, State, hfin, tm, tHonest, sHonest, htH, hsH,
    fun n key ρs hk hn hρs => ?_⟩
  · by_contra htrue
    exact headTrueRel_not_mem_false ((hmem [false]).mpr ⟨table, by simpa using htrue⟩)
  · have hrun := hverify n key [true] (compile ([true], [true])) ρs hk hn hρs
    have hok :
        kilianVerify H V key [true] (kilianCommit H V key [true] (compile ([true], [true])))
          ρs (kilianRespond H V key [true] (compile ([true], [true])) ρs) = true :=
      kilianVerify_kilianRespond (hacc [true] [true] headTrueRel_witness) key (hH.length_eq key) hρs
    simpa only [hok] using hrun.2.2

-- Non-vacuous `exists_micaliCSProof_of_npRelation` client on `headTrueRel`.
example :
    ∃ (V : PCPVerifier (List Bool)) (compile : List Bool × List Bool → List Bool),
      V.PolyTime encBits ∧
      ComputableInPolyTime compile (encProd encBits encBits) encBits ∧
      (∀ σ m, micaliHonestGame V [true] (compile ([true], [true])) σ m = PMF.pure true) ∧
      (∀ table, V.tableVerifier ([false], table) = false) := by
  obtain ⟨V, compile, _, _, hV, _, _, hcompile, hmem, _, hcomplete, -, -⟩ :=
    exists_micaliCSProof_of_npRelation headTrueRel
  refine ⟨V, compile, hV, hcompile, hcomplete [true] [true] headTrueRel_witness, fun table => ?_⟩
  by_contra htrue
  exact headTrueRel_not_mem_false ((hmem [false]).mpr ⟨table, by simpa using htrue⟩)

-- Non-vacuous `exists_micaliCSProof_of_npRelation` client on `SAT.npRelation` with a concrete
-- satisfiable formula (`x₀`) and an unsatisfiable formula (empty clause).
example :
    let φSat : CNF ℕ := [[(0, true)]]
    let wSat : List Bool := SAT.padCertificate φSat [true]
    let φUnsat : CNF ℕ := [[]]
    ∃ (V : PCPVerifier (CNF ℕ)) (compile : CNF ℕ × List Bool → List Bool),
      V.PolyTime encCNF ∧
      ComputableInPolyTime compile (encProd encCNF encBits) encBits ∧
      V.tableVerifier (φSat, compile (φSat, wSat)) = true ∧
      (∀ σ m, micaliHonestGame V φSat (compile (φSat, wSat)) σ m = PMF.pure true) ∧
      (∀ table, V.tableVerifier (φUnsat, table) = false) := by
  have hw : SAT.npRelation.IsWitness [[(0, true)]] (SAT.padCertificate [[(0, true)]] [true]) :=
    SAT.isWitness_npRelation_iff.2 ⟨SAT.length_padCertificate (by decide), by decide⟩
  have hunsat : ([[]] : CNF ℕ) ∉ SAT.npRelation.language := by
    rw [SAT.language_npRelation]
    rintro ⟨σ, hσ⟩
    simp at hσ
  obtain ⟨V, compile, _, _, hV, _, _, hcompile, hmem, hacc, hcomplete, -, -⟩ :=
    exists_micaliCSProof_of_npRelation SAT.npRelation
  exact ⟨V, compile, hV, hcompile, hacc _ _ hw, hcomplete _ _ hw,
    fun table => Bool.eq_false_iff.mpr fun htrue => hunsat ((hmem [[]]).mpr ⟨table, htrue⟩)⟩

end CslibFrontierTests.Crypto.KilianNP

end
