/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Kilian
import CslibFrontierTests.Crypto.MerkleTestHash
import CslibFrontier.Crypto.Computational.Kilian.NP
import CslibFrontier.Tactic.PPT
import CslibFrontier.Crypto.Computational.Kilian.Succinct
import CslibFrontier.Crypto.Computational.Kilian.Extraction
import CslibFrontier.Crypto.Computational.Kilian.Knowledge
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

-- Non-vacuous `HashFamily.kilianTableExtraction_npRelation` client on `headTrueRel`.
example {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    ∃ (V : PCPVerifier (List Bool)) (compile : List Bool × List Bool → List Bool),
      ComputableInPolyTime compile (encProd encBits encBits) encBits ∧
      (∀ ext : KilianExtractedTable (List Bool),
        1 * 2 ^ V.coins ext.stmt <
          2 * acceptCount
            (fun y => V.accepts y.1 (V.proofOfTable ext.stmt ext.table) y.2)
            ext.stmt (V.coins ext.stmt) →
        ∃ w, headTrueRel.IsWitness ext.stmt w) ∧
      ∀ (P : KilianProver (List Bool)), P.IsPPT encBits →
        ∃ T : ℕ → ℕ,
          ComputableInPolyTime T encUnary encUnary ∧
          IsPPT (encKilianExtractedTable encBits) (kilianTableExtractor H V P T) ∧
          ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
            ∀ n : ℕ,
              Game.succProbability (ProbComp.eval (kilianAcceptGame H V P n)) ≤
                Game.succProbability (ProbComp.eval (kilianExtractionFracGame H V P T 1 2 n)) +
                  ((n + 1 : ℕ) : ℝ≥0)⁻¹ + ν n := by
  obtain ⟨V, compile, _, _, -, -, hcompile, -, hwit, hext⟩ :=
    hH.kilianTableExtraction_npRelation encBits headTrueRel
  exact ⟨V, compile, hcompile, hwit, fun P hP => hext P hP id ComputableInPolyTime.id'⟩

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

-- Unified NP argument with bounded-prefix verifier & table extraction on `headTrueRel`.
example {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    ∃ (V : PCPVerifier (List Bool)) (compile : List Bool × List Bool → List Bool),
      ComputableInPolyTime compile (encProd encBits encBits) encBits ∧
      (∀ n, ProbComp.eval (kilianHonestRawBoundedGame H V [true] (compile ([true], [true])) n) =
        PMF.pure true) ∧
      KilianRawSound H V encBits headTrueRel.language ∧
      (∀ (P : KilianRawProver (List Bool)), P.IsPPT encBits →
        ∃ T R_rep : ℕ → ℕ,
          ComputableInPolyTime T encUnary encUnary ∧
          ComputableInPolyTime R_rep encUnary encUnary ∧
          IsPPT (encSilentOption (encKilianExtractedTable encBits))
            (fun n _ => kilianAmplifiedExtractor H V P.toKilianProver T R_rep 1 2 n) ∧
          (∀ (n : ℕ) (ext : KilianExtractedTable (List Bool)),
            some ext ∈ (ProbComp.eval
              (kilianAmplifiedExtractor H V P.toKilianProver T R_rep 1 2 n)).support →
              ∃ w, headTrueRel.IsWitness ext.stmt w) ∧
          ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
            ∀ n : ℕ,
              ((n + 1 : ℕ) : ℝ≥0)⁻¹ + ((n + 1 : ℕ) : ℝ≥0)⁻¹ + ν n ≤
                Game.succProbability (ProbComp.eval (kilianRawAcceptGame H V P n)) →
              1 - (Game.succProbability (ProbComp.eval
                (kilianAmplifiedExtractionGame H V P.toKilianProver T R_rep 1 2 n)) : ℝ) ≤
                (1 / 2 : ℝ) ^ n) := by
  obtain ⟨V, compile, _, _, -, -, -, hcompile, -, -, -, -, hhonest, -, -, -, hrawSound, -,
    -, hrawExt⟩ :=
    exists_kilianSuccinctTableExtractionArgument_of_npRelation hH encBits headTrueRel
  refine ⟨V, compile, hcompile, fun n => (hhonest [true] [true] headTrueRel_witness n).1,
    hrawSound, fun P hP => ?_⟩
  obtain ⟨T, R_rep, hT, hR, hExt, hsupp, ν, hν, hamp⟩ :=
    hrawExt P hP id id ComputableInPolyTime.id' ComputableInPolyTime.id'
  exact ⟨T, R_rep, hT, hR, hExt, fun n ext hex => (hsupp n ext hex).2, ν, hν, hamp⟩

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

-- Concrete instantiation of `computableInTimeAndSpace_kilianVerify_of_isPPT` on `constantProver`.
example :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State)
      (tAdv sAdv : ℕ → ℕ),
      PolynomiallyBounded tAdv ∧ PolynomiallyBounded sAdv ∧
      ∀ (n : ℕ) (key : List Bool), key.length = n →
        ∀ cm ∈ (ProbComp.eval (constantProver.commit n key)).support,
          ∀ ρs ∈ (ProbComp.eval (kilianChallenges toyVerifier n cm.stmt)).support,
            ∀ resp ∈ (ProbComp.eval (constantProver.answer n cm.state ρs)).support,
              let view : KilianView (List Bool) :=
                { key := key, stmt := cm.stmt, root := cm.root,
                  challenges := ρs, response := resp }
              tm.ComputesInTimeAndSpace (encKilianView encBits view)
                (encBool (kilianVerify constHash toyVerifier key cm.stmt cm.root ρs resp))
                (tAdv n) (sAdv n) := by
  obtain ⟨k, State, hfin, tm, tAdv, sAdv, ht, hs, hrun⟩ :=
    computableInTimeAndSpace_kilianVerify_of_isPPT (H := constHash) (V := toyVerifier)
      polyTime_constHash length_constHash polyTime_toyVerifier
      (c := 1) (fun _ => by simp [toyVerifier]) isPPT_constantProver
  exact ⟨k, State, hfin, tm, tAdv, sAdv, ht, hs, hrun⟩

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
