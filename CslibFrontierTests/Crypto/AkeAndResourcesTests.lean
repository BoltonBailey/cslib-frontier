/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann, Karn Seth
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.AuthenticatedKeyExchange.Concrete
import CslibFrontier.Crypto.Game.AttackResources
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Crypto.Game.StageControl
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Tactic.PPT

/-!
# Attack resource models, AKE model, and concrete security framework tests

Consolidated attack-resource accounting checks, authenticated key-exchange model tests,
and concrete security framework boundary witnesses.
-/

set_option linter.privateModule false

/-! ## AttackResources -/

section AttackResourcesSection

namespace Cslib.Tests.AttackResources

open Cslib Cslib.Crypto
open scoped NNReal

/-- A nonconstant installed inventory. Adversary, reducer and generic programs have different
roles. The two `program` entries are distinct stored copies, so both contribute. -/
def sampleInventory (n : ℕ) : List Game.InstalledArtifact :=
  [{ kind := .adversary, bits := n + 1 },
    { kind := .reducer, bits := 2 * n + 1 },
    { kind := .program, bits := 3 * n + 1 },
    { kind := .program, bits := 4 * n + 1 },
    { kind := .generatedProgram, bits := 5 * n + 1 },
    { kind := .generator, bits := 6 * n + 1 },
    { kind := .compiler, bits := 7 * n + 1 },
    { kind := .interpreter, bits := 8 * n + 1 },
    { kind := .controller, bits := 9 * n + 1 },
    { kind := .handler, bits := 10 * n + 1 },
    { kind := .table, bits := 11 * n + 1 }]

/-- Every online phase has pairwise-distinct, nonconstant time and workspace sentinels. Their
ordered vectors expose field substitutions; their aggregate exposes missing or duplicate time. -/
def sampleOnlinePhases (n : ℕ) : Game.OnlinePhaseLedger where
  inputRead := { time := 17 * (n + 1), workspace := 30 * (n + 1) }
  compiler := { time := 18 * (n + 1), workspace := 31 * (n + 1) }
  compilerOutputCopy := { time := 19 * (n + 1), workspace := 32 * (n + 1) }
  marshalling := { time := 20 * (n + 1), workspace := 33 * (n + 1) }
  tags := { time := 21 * (n + 1), workspace := 34 * (n + 1) }
  dispatch := { time := 22 * (n + 1), workspace := 35 * (n + 1) }
  queryRequest := { time := 23 * (n + 1), workspace := 36 * (n + 1) }
  queryReply := { time := 24 * (n + 1), workspace := 37 * (n + 1) }
  handler := { time := 25 * (n + 1), workspace := 38 * (n + 1) }
  interpreter := { time := 26 * (n + 1), workspace := 39 * (n + 1) }
  controller := { time := 27 * (n + 1), workspace := 40 * (n + 1) }
  outputProduction := { time := 28 * (n + 1), workspace := 41 * (n + 1) }
  outputCopy := { time := 29 * (n + 1), workspace := 42 * (n + 1) }

/-- Executed compiler coordinates used by both separate and inlined installation clients. -/
def sampleCompilerExecution (n : ℕ) : Game.ExecutedCompilerResources where
  inputBits := 2 * n + 1
  outputBits := 5 * n + 1

/-- Full execution coordinates, including initial input and final-output copying. -/
def sampleExecution (n : ℕ) : Game.AttackExecutionResources where
  inputBits := 12 * n + 1
  onlineTime := 299 * n + 299
  onlineWorkspace := 42 * n + 42
  phases := sampleOnlinePhases n
  compiler := sampleCompilerExecution n
  randomBits := 14 * n + 1
  classicalQueries := 15 * n + 1
  quantumQueries := 16 * n + 1
  qubits := 17 * n + 1
  gates := 18 * n + 1
  requestBits := 19 * n + 1
  replyBits := 20 * n + 1
  outputBits := 16 * n + 1

/-- A nonconstant profile exercising every installed, compiler, online, oracle and communication
coordinate. The compiler runs online here: its time is included in `onlineTime`, its workspace fits
the online peak, and its generated program is a distinct installed occurrence. -/
def sampleResources (n : ℕ) : Game.AttackResources :=
  ⟨sampleInventory n, sampleExecution n⟩

/-- Per-kind sums keep adversary and reducer storage separate from both generic-program copies. -/
theorem sampleInstalledBits_at_two :
    (sampleResources 2).adversaryBits = 3 ∧
      (sampleResources 2).reducerBits = 5 ∧
      (sampleResources 2).programBits = 16 ∧
      (sampleResources 2).generatedProgramBits = 11 ∧
      (sampleResources 2).generatorBits = 13 ∧
      (sampleResources 2).compilerBits = 15 ∧
      (sampleResources 2).interpreterBits = 17 ∧
      (sampleResources 2).controllerBits = 19 ∧
      (sampleResources 2).handlerBits = 21 ∧
      (sampleResources 2).tableBits = 23 := by
  decide

/-- The explicit ordered vectors catch substitutions as well as omissions. Their time sum uses
every phase exactly once, while the workspace aggregate is the maximum rather than a sum. -/
theorem sampleOnlineSentinels_at_two :
    (sampleOnlinePhases 2).asList.length = 13 ∧
      (sampleOnlinePhases 2).asList.map (fun phase => phase.time) =
        [51, 54, 57, 60, 63, 66, 69, 72, 75, 78, 81, 84, 87] ∧
      (sampleOnlinePhases 2).asList.map (fun phase => phase.workspace) =
        [90, 93, 96, 99, 102, 105, 108, 111, 114, 117, 120, 123, 126] ∧
      (sampleOnlinePhases 2).totalTime = 897 ∧
      (sampleOnlinePhases 2).peakWorkspace = 126 := by
  decide

/-- A handler and table/advice hardwired into the retained main program are not separately
installed occurrences and therefore are not charged again under their independent categories. -/
def hardwiredStaticResources (n : ℕ) : Game.AttackResources :=
  ⟨[{ kind := .program, bits := 12 * n + 3 }], sampleExecution n⟩

theorem hardwiredStatic_not_doubleCounted (n : ℕ) :
    (hardwiredStaticResources n).adversaryBits = 0 ∧
      (hardwiredStaticResources n).reducerBits = 0 ∧
      (hardwiredStaticResources n).programBits = 12 * n + 3 ∧
      (hardwiredStaticResources n).handlerBits = 0 ∧
      (hardwiredStaticResources n).tableBits = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Pre-compilation base inventory for `sampleInventory n` (omitting the emitted
`generatedProgram` entry). -/
def sampleBaseInventory (n : ℕ) : List Game.InstalledArtifact :=
  [{ kind := .adversary, bits := n + 1 },
    { kind := .reducer, bits := 2 * n + 1 },
    { kind := .program, bits := 3 * n + 1 },
    { kind := .program, bits := 4 * n + 1 },
    { kind := .generator, bits := 6 * n + 1 },
    { kind := .compiler, bits := 7 * n + 1 },
    { kind := .interpreter, bits := 8 * n + 1 },
    { kind := .controller, bits := 9 * n + 1 },
    { kind := .handler, bits := 10 * n + 1 },
    { kind := .table, bits := 11 * n + 1 }]

/-- A model-specific compiler certificate ties installation mode/size and input/output lengths to
the compiler and compiler-output-copy ledger phases. -/
def SampleCompilerCertifies (n : ℕ)
    (installation : Game.CompilerInstallation)
    (resources : Game.ExecutedCompilerResources)
    (compilerPhase outputCopyPhase : Game.OnlinePhaseResources) : Prop :=
  (installation = .separatelyInstalled (7 * n + 1) ∨
      installation = .inlinedIntoProgram (12 * n + 2)) ∧
    resources.inputBits = 2 * n + 1 ∧
    resources.outputBits = 5 * n + 1 ∧
    compilerPhase.time = 18 * (n + 1) ∧
    compilerPhase.workspace = 31 * (n + 1) ∧
    outputCopyPhase.time = 19 * (n + 1) ∧
    outputCopyPhase.workspace = 32 * (n + 1) ∧
    resources.outputBits ≤ compilerPhase.time ∧
    resources.outputBits ≤ outputCopyPhase.time

/-- Separate compiler installation charges the compiler occurrence and emitted generated-program
occurrence, and connects installation mode/size and every compiler coordinate to the certificate. -/
theorem sampleCompiler_accounted (n : ℕ) :
    Game.AttackResources.AccountsForExecutedCompiler SampleCompilerCertifies n
      (.separatelyInstalled (7 * n + 1)) (sampleBaseInventory n) (sampleResources n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Game.CompilerInstallation.IsInInventory, sampleBaseInventory]
  · change (sampleInventory n).Perm
      ({ kind := .generatedProgram, bits := 5 * n + 1 } :: sampleBaseInventory n)
    simp only [sampleInventory, sampleBaseInventory]
    exact List.perm_middle (l₁ := [_, _, _, _]) (l₂ := [_, _, _, _, _, _])
  · simp only [SampleCompilerCertifies, sampleResources, sampleExecution,
      sampleCompilerExecution, sampleOnlinePhases, true_or, true_and]
    constructor <;> omega
  · change 18 * (n + 1) + 19 * (n + 1) ≤ 299 * n + 299
    omega
  · change 31 * (n + 1) ≤ 42 * n + 42
    omega
  · change 32 * (n + 1) ≤ 42 * n + 42
    omega

/-- Pre-compilation base inventory for the inlined-compiler client. -/
def inlinedBaseInventory (n : ℕ) : List Game.InstalledArtifact :=
  [{ kind := .program, bits := 12 * n + 2 }]

/-- The same executed compiler may be inlined into one installed main program. No separate
compiler occurrence is present or charged; the emitted program remains a distinct occurrence. -/
def inlinedCompilerResources (n : ℕ) : Game.AttackResources :=
  ⟨[{ kind := .program, bits := 12 * n + 2 },
    { kind := .generatedProgram, bits := 5 * n + 1 }], sampleExecution n⟩

theorem inlinedCompiler_accounted (n : ℕ) :
    (inlinedCompilerResources n).compilerBits = 0 ∧
      Game.AttackResources.AccountsForExecutedCompiler SampleCompilerCertifies n
        (.inlinedIntoProgram (12 * n + 2)) (inlinedBaseInventory n)
        (inlinedCompilerResources n) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Game.CompilerInstallation.IsInInventory, inlinedBaseInventory]
  · exact List.Perm.swap _ _ []
  · simp only [SampleCompilerCertifies, inlinedCompilerResources, sampleExecution,
      sampleCompilerExecution, sampleOnlinePhases, or_true, true_and]
    constructor <;> omega
  · change 18 * (n + 1) + 19 * (n + 1) ≤ 299 * n + 299
    omega
  · change 31 * (n + 1) ≤ 42 * n + 42
    omega
  · change 32 * (n + 1) ≤ 42 * n + 42
    omega

/-- Negative witness: replacing the compiler occurrence with a 0-bit dummy entry fails
`AccountsForExecutedCompiler` because `Certifies` inspects `installation`. -/
theorem not_sampleCompiler_accounted_zero_bits (n : ℕ) :
    ¬ Game.AttackResources.AccountsForExecutedCompiler SampleCompilerCertifies n
        (.separatelyInstalled 0) [{ kind := .compiler, bits := 0 }]
        ⟨[{ kind := .generatedProgram, bits := 5 * n + 1 }, { kind := .compiler, bits := 0 }],
          sampleExecution n⟩ := by
  rintro ⟨_, _, hcert, _⟩
  rcases hcert.1 with h | h <;> cases h

/-- Negative witness: `.inlinedIntoProgram` is rejected whenever `baseInventory` still contains a
separate `.compiler` occurrence, even if the `.program` entry, `List.Perm`, certificate, and all
online phase bounds hold (quantified over arbitrary `Certifies`). -/
theorem not_sampleCompiler_accounted_inlined_with_compiler (n : ℕ)
    (Certifies : ℕ → Game.CompilerInstallation → Game.ExecutedCompilerResources →
      Game.OnlinePhaseResources → Game.OnlinePhaseResources → Prop) :
    ¬ Game.AttackResources.AccountsForExecutedCompiler Certifies n
        (.inlinedIntoProgram (12 * n + 2))
        ({ kind := .compiler, bits := 7 * n + 1 } :: inlinedBaseInventory n)
        ⟨{ kind := .compiler, bits := 7 * n + 1 } ::
            (inlinedCompilerResources n).installedArtifacts,
          sampleExecution n⟩ := by
  rintro ⟨hinv, _⟩
  simp [Game.CompilerInstallation.IsInInventory, inlinedBaseInventory] at hinv

/-- Negative witness: when `baseInventory` already stores an offline `(5 * n + 1)`-bit
`generatedProgram` occurrence, `AccountsForExecutedCompiler` rejects reusing that single entry
without charging a second occurrence (`generatedProgramBits` must equal `10 * n + 2`). -/
theorem not_sampleCompiler_accounted_reused_generatedProgram (n : ℕ) :
    ¬ Game.AttackResources.AccountsForExecutedCompiler SampleCompilerCertifies n
        (.separatelyInstalled (7 * n + 1)) (sampleInventory n) (sampleResources n) := by
  intro hacc
  have hbits := Game.AttackResources.generatedProgramBits_of_accountsForExecutedCompiler hacc
  have h1 : (sampleResources n).generatedProgramBits = 5 * n + 1 := by
    simp [Game.AttackResources.generatedProgramBits, Game.AttackResources.artifactBits,
      Game.InstalledArtifact.installedBits, sampleResources, sampleInventory]
  have h2 : Game.InstalledArtifact.installedBits (sampleInventory n) .generatedProgram =
      5 * n + 1 := by
    simp [Game.InstalledArtifact.installedBits, sampleInventory]
  rw [h1, h2] at hbits
  change 5 * n + 1 = (5 * n + 1) + (5 * n + 1) at hbits
  omega

/-- A model-specific whole-attack certificate connects initial input, emitted output, production
and output copying to the declared online execution. -/
def SampleAttackCertifies (n : ℕ)
    (resources : Game.AttackExecutionResources) : Prop :=
  resources.inputBits = 12 * n + 1 ∧
    resources.outputBits = 16 * n + 1 ∧
    resources.phases = sampleOnlinePhases n ∧
    resources.outputBits ≤ resources.phases.outputProduction.time ∧
    resources.outputBits ≤ resources.phases.outputCopy.time

/-- The model certificate covers every phase, and the declared online time and workspace are the
exact ledger sum and peak rather than additional charges. -/
theorem sampleOnlinePhases_accounted (n : ℕ) :
    Game.AttackResources.AccountsForOnlinePhases SampleAttackCertifies n
      (sampleResources n) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [SampleAttackCertifies, sampleResources, sampleExecution, sampleOnlinePhases,
      true_and]
    constructor <;> omega
  · change (sampleOnlinePhases n).totalTime = 299 * n + 299
    simp [Game.OnlinePhaseLedger.totalTime, Game.OnlinePhaseLedger.asList,
      sampleOnlinePhases]
    omega
  · change (sampleOnlinePhases n).peakWorkspace = 42 * n + 42
    simp [Game.OnlinePhaseLedger.peakWorkspace, Game.OnlinePhaseLedger.asList,
      sampleOnlinePhases]
    omega

theorem sampleOutput_accounted (n : ℕ) :
    Game.AttackResources.AccountsForOutput SampleAttackCertifies n (sampleResources n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [SampleAttackCertifies, sampleResources, sampleExecution, sampleOnlinePhases,
      true_and]
    constructor <;> omega
  · change 17 * (n + 1) + 28 * (n + 1) + 29 * (n + 1) ≤ 299 * n + 299
    omega
  · change 30 * (n + 1) ≤ 42 * n + 42
    omega
  · change 41 * (n + 1) ≤ 42 * n + 42
    omega
  · change 42 * (n + 1) ≤ 42 * n + 42
    omega

/-- Offline compilation contributes no compiler execution costs, while its generated program is
still a nonconstant installed occurrence and the attack's own output remains explicit. -/
def offlinePhases (n : ℕ) : Game.OnlinePhaseLedger where
  inputRead := { time := n, workspace := n + 1 }
  compiler := { time := 0, workspace := 0 }
  compilerOutputCopy := { time := 0, workspace := 0 }
  marshalling := { time := 0, workspace := 0 }
  tags := { time := 0, workspace := 0 }
  dispatch := { time := 0, workspace := 0 }
  queryRequest := { time := 0, workspace := 0 }
  queryReply := { time := 0, workspace := 0 }
  handler := { time := 0, workspace := 0 }
  interpreter := { time := 0, workspace := 0 }
  controller := { time := 0, workspace := 0 }
  outputProduction := { time := n + 1, workspace := n + 1 }
  outputCopy := { time := n + 1, workspace := n + 1 }

def offlineCompiledResources (n : ℕ) : Game.AttackResources :=
  ⟨[{ kind := .program, bits := 2 * n + 1 },
    { kind := .generatedProgram, bits := n + 1 }], {
    inputBits := n
    onlineTime := 3 * n + 2
    onlineWorkspace := n + 1
    phases := offlinePhases n
    compiler := { inputBits := 0, outputBits := 0 }
    randomBits := n
    classicalQueries := n
    quantumQueries := n
    qubits := n + 1
    gates := 2 * n + 1
    requestBits := n
    replyBits := n
    outputBits := n + 1 }⟩

theorem offlineCompilation_separate (n : ℕ) :
    (offlineCompiledResources n).programBits = 2 * n + 1 ∧
      (offlineCompiledResources n).generatedProgramBits = n + 1 ∧
      (offlineCompiledResources n).compilerBits = 0 ∧
      (offlineCompiledResources n).execution.compiler.inputBits = 0 ∧
      (offlineCompiledResources n).execution.compiler.outputBits = 0 ∧
      (offlineCompiledResources n).execution.phases.compiler.time = 0 ∧
      (offlineCompiledResources n).execution.phases.compiler.workspace = 0 ∧
      (offlineCompiledResources n).execution.phases.compilerOutputCopy.time = 0 ∧
      (offlineCompiledResources n).execution.phases.compilerOutputCopy.workspace = 0 := by
  simp [offlineCompiledResources, offlinePhases,
    Game.AttackResources.programBits, Game.AttackResources.generatedProgramBits,
    Game.AttackResources.compilerBits, Game.AttackResources.artifactBits,
    Game.InstalledArtifact.installedBits]

theorem offlinePhaseAggregates (n : ℕ) :
    (offlinePhases n).totalTime = 3 * n + 2 ∧
      (offlinePhases n).peakWorkspace = n + 1 := by
  constructor
  · simp [Game.OnlinePhaseLedger.totalTime, Game.OnlinePhaseLedger.asList, offlinePhases]
    omega
  · simp [Game.OnlinePhaseLedger.peakWorkspace, Game.OnlinePhaseLedger.asList, offlinePhases]

private theorem linearPhase_isPolynomial (timeCoeff workspaceCoeff : ℕ) :
    Game.OnlinePhaseResources.IsPolynomial
      (fun n => (⟨timeCoeff * (n + 1), workspaceCoeff * (n + 1)⟩ :
        Game.OnlinePhaseResources)) where
  time := by fun_prop
  workspace := by fun_prop

/-- Every named sample phase has independently polynomial time and workspace. -/
theorem sampleOnlinePhases_isPolynomial :
    Game.OnlinePhaseLedger.IsPolynomial sampleOnlinePhases where
  inputRead := by
    simpa [sampleOnlinePhases] using linearPhase_isPolynomial 17 30
  compiler := by
    simpa [sampleOnlinePhases] using linearPhase_isPolynomial 18 31
  compilerOutputCopy := by
    simpa [sampleOnlinePhases] using linearPhase_isPolynomial 19 32
  marshalling := by
    simpa [sampleOnlinePhases] using linearPhase_isPolynomial 20 33
  tags := by
    simpa [sampleOnlinePhases] using linearPhase_isPolynomial 21 34
  dispatch := by
    simpa [sampleOnlinePhases] using linearPhase_isPolynomial 22 35
  queryRequest := by
    simpa [sampleOnlinePhases] using linearPhase_isPolynomial 23 36
  queryReply := by
    simpa [sampleOnlinePhases] using linearPhase_isPolynomial 24 37
  handler := by
    simpa [sampleOnlinePhases] using linearPhase_isPolynomial 25 38
  interpreter := by
    simpa [sampleOnlinePhases] using linearPhase_isPolynomial 26 39
  controller := by
    simpa [sampleOnlinePhases] using linearPhase_isPolynomial 27 40
  outputProduction := by
    simpa [sampleOnlinePhases] using linearPhase_isPolynomial 28 41
  outputCopy := by
    simpa [sampleOnlinePhases] using linearPhase_isPolynomial 29 42

private theorem sampleArtifactBits_isPolynomial (kind : Game.InstalledArtifactKind) :
    PolynomiallyBounded fun n => (sampleResources n).artifactBits kind := by
  cases kind with
  | adversary =>
      simpa [sampleResources, sampleInventory,
        Game.AttackResources.artifactBits, Game.InstalledArtifact.installedBits] using
        (show PolynomiallyBounded (fun n => n + 1) by fun_prop)
  | reducer =>
      simpa [sampleResources, sampleInventory,
        Game.AttackResources.artifactBits, Game.InstalledArtifact.installedBits] using
        (show PolynomiallyBounded (fun n => 2 * n + 1) by fun_prop)
  | program =>
      simpa [sampleResources, sampleInventory,
        Game.AttackResources.artifactBits, Game.InstalledArtifact.installedBits] using
        (show PolynomiallyBounded (fun n => (3 * n + 1) + (4 * n + 1)) by fun_prop)
  | generatedProgram =>
      simpa [sampleResources, sampleInventory,
        Game.AttackResources.artifactBits, Game.InstalledArtifact.installedBits] using
        (show PolynomiallyBounded (fun n => 5 * n + 1) by fun_prop)
  | generator =>
      simpa [sampleResources, sampleInventory,
        Game.AttackResources.artifactBits, Game.InstalledArtifact.installedBits] using
        (show PolynomiallyBounded (fun n => 6 * n + 1) by fun_prop)
  | compiler =>
      simpa [sampleResources, sampleInventory,
        Game.AttackResources.artifactBits, Game.InstalledArtifact.installedBits] using
        (show PolynomiallyBounded (fun n => 7 * n + 1) by fun_prop)
  | interpreter =>
      simpa [sampleResources, sampleInventory,
        Game.AttackResources.artifactBits, Game.InstalledArtifact.installedBits] using
        (show PolynomiallyBounded (fun n => 8 * n + 1) by fun_prop)
  | controller =>
      simpa [sampleResources, sampleInventory,
        Game.AttackResources.artifactBits, Game.InstalledArtifact.installedBits] using
        (show PolynomiallyBounded (fun n => 9 * n + 1) by fun_prop)
  | handler =>
      simpa [sampleResources, sampleInventory,
        Game.AttackResources.artifactBits, Game.InstalledArtifact.installedBits] using
        (show PolynomiallyBounded (fun n => 10 * n + 1) by fun_prop)
  | table =>
      simpa [sampleResources, sampleInventory,
        Game.AttackResources.artifactBits, Game.InstalledArtifact.installedBits] using
        (show PolynomiallyBounded (fun n => 11 * n + 1) by fun_prop)

/-- The sample family is componentwise polynomial; no scalar resource sum is used. -/
theorem sampleResources_isPolynomial :
    Game.AttackResources.IsPolynomial sampleResources where
  adversaryBits := by
    simpa only [Game.AttackResources.adversaryBits] using
      sampleArtifactBits_isPolynomial .adversary
  reducerBits := by
    simpa only [Game.AttackResources.reducerBits] using
      sampleArtifactBits_isPolynomial .reducer
  programBits := by
    simpa only [Game.AttackResources.programBits] using
      sampleArtifactBits_isPolynomial .program
  generatedProgramBits := by
    simpa only [Game.AttackResources.generatedProgramBits] using
      sampleArtifactBits_isPolynomial .generatedProgram
  generatorBits := by
    simpa only [Game.AttackResources.generatorBits] using
      sampleArtifactBits_isPolynomial .generator
  compilerBits := by
    simpa only [Game.AttackResources.compilerBits] using
      sampleArtifactBits_isPolynomial .compiler
  interpreterBits := by
    simpa only [Game.AttackResources.interpreterBits] using
      sampleArtifactBits_isPolynomial .interpreter
  controllerBits := by
    simpa only [Game.AttackResources.controllerBits] using
      sampleArtifactBits_isPolynomial .controller
  handlerBits := by
    simpa only [Game.AttackResources.handlerBits] using
      sampleArtifactBits_isPolynomial .handler
  tableBits := by
    simpa only [Game.AttackResources.tableBits] using
      sampleArtifactBits_isPolynomial .table
  inputBits := by
    simpa only [sampleResources, sampleExecution] using
      (show PolynomiallyBounded (fun n => 12 * n + 1) by fun_prop)
  onlineTime := by
    simpa only [sampleResources, sampleExecution] using
      (show PolynomiallyBounded (fun n => 299 * n + 299) by fun_prop)
  onlineWorkspace := by
    simpa only [sampleResources, sampleExecution] using
      (show PolynomiallyBounded (fun n => 42 * n + 42) by fun_prop)
  phases := by
    simpa only [sampleResources, sampleExecution] using
      sampleOnlinePhases_isPolynomial
  compilerInputBits := by
    simpa only [sampleResources, sampleExecution, sampleCompilerExecution] using
      (show PolynomiallyBounded (fun n => 2 * n + 1) by fun_prop)
  compilerOutputBits := by
    simpa only [sampleResources, sampleExecution, sampleCompilerExecution] using
      (show PolynomiallyBounded (fun n => 5 * n + 1) by fun_prop)
  randomBits := by
    simpa only [sampleResources, sampleExecution] using
      (show PolynomiallyBounded (fun n => 14 * n + 1) by fun_prop)
  classicalQueries := by
    simpa only [sampleResources, sampleExecution] using
      (show PolynomiallyBounded (fun n => 15 * n + 1) by fun_prop)
  quantumQueries := by
    simpa only [sampleResources, sampleExecution] using
      (show PolynomiallyBounded (fun n => 16 * n + 1) by fun_prop)
  qubits := by
    simpa only [sampleResources, sampleExecution] using
      (show PolynomiallyBounded (fun n => 17 * n + 1) by fun_prop)
  gates := by
    simpa only [sampleResources, sampleExecution] using
      (show PolynomiallyBounded (fun n => 18 * n + 1) by fun_prop)
  requestBits := by
    simpa only [sampleResources, sampleExecution] using
      (show PolynomiallyBounded (fun n => 19 * n + 1) by fun_prop)
  replyBits := by
    simpa only [sampleResources, sampleExecution] using
      (show PolynomiallyBounded (fun n => 20 * n + 1) by fun_prop)
  outputBits := by
    simpa only [sampleResources, sampleExecution] using
      (show PolynomiallyBounded (fun n => 16 * n + 1) by fun_prop)

/-- The finite predicate records the exact profile and requires the model-specific compiler and
whole-execution certificates. It derives no existential program. -/
def WithinSample (n : ℕ) (budget : Game.AttackResources)
    (_adversary : ℕ → Bool) : Prop :=
  (sampleResources n).Fits budget ∧
    Game.AttackResources.AccountsForExecutedCompiler SampleCompilerCertifies n
      (.separatelyInstalled (7 * n + 1)) (sampleBaseInventory n) (sampleResources n) ∧
    Game.AttackResources.AccountsForOnlinePhases SampleAttackCertifies n
      (sampleResources n) ∧
    Game.AttackResources.AccountsForOutput SampleAttackCertifies n (sampleResources n)

/-- A deliberately neutral game family used to isolate the resource bridge. -/
noncomputable def sampleGame (adversary : ℕ → Bool) (n : ℕ) : Game :=
  PMF.pure (adversary n)

/-- Finite indistinguishability under the exact nonconstant componentwise profile. -/
theorem indistinguishableWithin_sampleGame :
    Game.IndistinguishableWithin sampleGame sampleGame WithinSample (fun _ _ => 0) :=
  Game.IndistinguishableWithin.refl sampleGame WithinSample

/-- The finite bound lifts along the supplied nonconstant polynomial schedule. -/
theorem indistinguishable_sampleGame :
    Game.Indistinguishable sampleGame sampleGame (fun _ => True) := by
  refine indistinguishableWithin_sampleGame.indistinguishable_attackResources ?_ ?_
  · intro adversary _
    exact ⟨sampleResources, sampleResources_isPolynomial, fun n => by
      exact ⟨Game.AttackResources.fits_refl (sampleResources n),
        sampleCompiler_accounted n, sampleOnlinePhases_accounted n,
        sampleOutput_accounted n⟩⟩
  · intro schedule _
    exact negligible_zero

end Cslib.Tests.AttackResources

end AttackResourcesSection

/-! ## AuthenticatedKeyExchangeModel -/

section AuthenticatedKeyExchangeModelSection

namespace CslibFrontierTests.Crypto.AuthenticatedKeyExchangeModel

open Cslib Cslib.Probability Cslib.Crypto.AKE Turing.MultiTapeTM

/-! ### Fixtures for rule-table checks -/

private def alice : List Bool := [false]
private def bob : List Bool := [true]
private def eve : List Bool := [true, true]

/-- Minimal 2-bit-key protocol whose `step` outputs `bob` as partner and `[true, false]` as
session key. -/
private def sampleProtocol : Protocol where
  keyLength := fun _ => 2
  ttpInit := fun _ => pure []
  registerHonest := fun input => pure ⟨input.ttp, []⟩
  registerCorrupt := fun input => pure ⟨input.ttp, []⟩
  ttpStep := fun input => pure ⟨input.ttp, []⟩
  step := fun _ => pure ⟨[], [], .finished, bob, [true, false]⟩
  keyLength_polyTime := by ppt
  ttpInit_ppt := by ppt
  registerHonest_ppt := by ppt
  registerCorrupt_ppt := by ppt
  ttpStep_ppt := by ppt
  step_ppt := by ppt
  key_length := fun _ _ hout _ => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    rfl
  sizeBound := fun _ => 2
  sizeBound_polyTime := by ppt
  registerHonest_ttp_length := fun _ _ hout => by simp_all
  registerHonest_output_length := fun _ _ hout => by simp_all
  registerCorrupt_ttp_length := fun _ _ hout => by simp_all
  ttpStep_ttp_length := fun _ _ hout => by simp_all
  step_state_length := fun _ _ hout => by simp_all

private def mkInst (u p : List Bool) (r : Role) (ph : Phase) (k : List Bool)
    (cls : Option Classification) (esk : Option (List Bool)) : Instance :=
  ⟨u, [], r, [], ph, p, k, cls, esk⟩

private def mkState (hs cs : List (List Bool)) (is : List Instance) : Challenger :=
  ⟨[], hs.map (⟨·, []⟩), cs, is, []⟩

private def aliceInst : Instance :=
  mkInst alice bob .left .finished [true, false] none none

private def bobFresh : Instance :=
  mkInst bob alice .right .finished [false, true] (some .fresh) (some [true, true])

/-! ### Rule table of `effectiveKey` -/

example :
    ProbComp.eval
        (effectiveKey sampleProtocol 0 .vulnerable false aliceInst (mkState [alice] [bob] [])) =
      PMF.pure (some [true, false]) := by
  simp [effectiveKey, mkState, aliceInst, mkInst, Challenger.isCorrupt, alice, bob]

example :
    ProbComp.eval
        (effectiveKey sampleProtocol 0 .vulnerable false aliceInst (mkState [alice, bob] [] [])) =
      PMF.pure none := by
  simp [effectiveKey, mkState, aliceInst, mkInst, Challenger.isCorrupt]

example :
    ProbComp.eval
        (effectiveKey sampleProtocol 0 .vulnerable true aliceInst (mkState [alice, bob] [] [])) =
      PMF.pure (some [true, false]) := by
  simp [effectiveKey, mkState, aliceInst, mkInst]

example :
    ProbComp.eval
        (effectiveKey sampleProtocol 0 .fresh false aliceInst (mkState [alice, bob] [] [])) =
      (BitString.uniformList 2).map some := by
  simp [effectiveKey, mkState, aliceInst, mkInst, Challenger.isRegistered, Challenger.isHonest,
    Challenger.findHonest, Challenger.isCorrupt, alice, bob, sampleProtocol]

example :
    ProbComp.eval
        (effectiveKey sampleProtocol 0 .fresh false aliceInst (mkState [alice] [bob] [])) =
      (BitString.uniformList 2).map some := by
  simp [effectiveKey, mkState, aliceInst, mkInst, Challenger.isRegistered, Challenger.isHonest,
    Challenger.findHonest, Challenger.isCorrupt, alice, bob, sampleProtocol]

example :
    ProbComp.eval
        (effectiveKey sampleProtocol 0 .fresh false aliceInst (mkState [alice] [] [])) =
      PMF.pure none := by
  simp [effectiveKey, mkState, aliceInst, mkInst, Challenger.isRegistered, Challenger.isHonest,
    Challenger.findHonest, Challenger.isCorrupt, alice, bob]

example :
    ProbComp.eval (effectiveKey sampleProtocol 0 (.connected 0) false aliceInst
        (mkState [alice, bob] [] [bobFresh])) =
      PMF.pure (some [true, true]) := by
  simp [effectiveKey, mkState, aliceInst, bobFresh, Instance.compatible_iff,
    Challenger.hasConnection, mkInst, alice, bob]

example :
    ProbComp.eval (effectiveKey sampleProtocol 0 (.connected 0) false aliceInst
        (mkState [alice, bob] []
          [mkInst bob alice .right .finished [false, true] (some .fresh) none])) =
      PMF.pure none := by
  simp [effectiveKey, mkState, aliceInst, Instance.compatible_iff, Challenger.hasConnection, mkInst,
    alice, bob]

example :
    ProbComp.eval (effectiveKey sampleProtocol 0 (.connected 0) false aliceInst
        (mkState [alice, bob] [] [bobFresh,
          mkInst alice bob .left .finished [] (some (.connected 0)) (some [true, true])])) =
      PMF.pure none := by
  simp [effectiveKey, mkState, aliceInst, bobFresh, Instance.compatible_iff,
    Challenger.hasConnection, mkInst]

example :
    ProbComp.eval (effectiveKey sampleProtocol 0 (.connected 0) false aliceInst
        (mkState [alice, bob] []
          [mkInst bob alice .left .finished [false, true] (some .fresh) (some [true, true])])) =
      PMF.pure none := by
  simp [effectiveKey, mkState, aliceInst, Instance.compatible_iff, mkInst]

example :
    ProbComp.eval (effectiveKey sampleProtocol 0 (.connected 0) false aliceInst
        (mkState [alice, bob, eve] []
          [mkInst bob eve .right .finished [false, true] (some .fresh) (some [true, true])])) =
      PMF.pure none := by
  simp [effectiveKey, mkState, aliceInst, Instance.compatible_iff, mkInst, alice, eve]

example :
    ProbComp.eval (effectiveKey sampleProtocol 0 (.connected 0) false aliceInst
        (mkState [alice, bob] []
          [mkInst bob alice .right .finished [false, true] (some .vulnerable)
            (some [true, true])])) =
      PMF.pure none := by
  simp [effectiveKey, mkState, aliceInst, mkInst]

example :
    ProbComp.eval (effectiveKey sampleProtocol 0 (.connected 0) false aliceInst
        (mkState [alice, bob] []
          [mkInst bob alice .right .running [false, true] (some .fresh) (some [true, true])])) =
      PMF.pure none := by
  simp [effectiveKey, mkState, aliceInst, Instance.compatible_iff, mkInst]

example :
    ProbComp.eval (effectiveKey sampleProtocol 0 (.connected 0) false aliceInst
        (mkState [alice, bob] [] [aliceInst])) =
      PMF.pure none := by
  simp [effectiveKey, mkState, aliceInst, Instance.compatible_iff, mkInst]

example :
    ProbComp.eval (effectiveKey sampleProtocol 0 (.connected 1) false aliceInst
        (mkState [alice, bob] [] [bobFresh])) =
      PMF.pure none := by
  simp [effectiveKey, mkState]

/-! ### Coordinator ruling 8: `Idealization.exposed` changes the reply -/

private def sRunning : Challenger :=
  mkState [alice, bob] [] [mkInst alice bob .left .running [] none none]

private def idlDefault : Idealization where
  partner := fun _ => .vulnerable

private def idlExposed : Idealization where
  partner := fun _ => .vulnerable
  exposed := fun _ i => i == 0

/-- Under default `exposed` (`fun _ _ => false`), `.deliver` on a `.vulnerable` instance with an
honest partner returns the `error` (`none`) reply. -/
theorem eval_deliver_exposed_false :
    (ProbComp.eval (challenger sampleProtocol 0 (some idlDefault)
        (.deliver, encProd encBits encBits ([], [])) sRunning)).map Prod.fst =
      PMF.pure (encDeliverReply ⟨[], .finished, bob, none⟩) := by
  rw [challenger_deliver_of_running _ _ _ _ _ (mkInst alice bob .left .running [] none none)
    (by rw [undelimit_encProd_encBits]; rfl) rfl
    (by rw [dropDelimited_encProd_encBits]; simp [Protocol.TooLong, sampleProtocol])]
  rw [undelimit_encProd_encBits, dropDelimited_encProd_encBits]
  simp [sRunning, mkState, mkInst, sampleProtocol, idlDefault, effectiveKey, Challenger.isCorrupt]

/-- Setting `Idealization.exposed` to a non-default predicate changes the returned `DeliverReply`
from `none` (`error`) to `some [true, false]`. -/
theorem eval_deliver_exposed_true :
    (ProbComp.eval (challenger sampleProtocol 0 (some idlExposed)
        (.deliver, encProd encBits encBits ([], [])) sRunning)).map Prod.fst =
      PMF.pure (encDeliverReply ⟨[], .finished, bob, some [true, false]⟩) := by
  rw [challenger_deliver_of_running _ _ _ _ _ (mkInst alice bob .left .running [] none none)
    (by rw [undelimit_encProd_encBits]; rfl) rfl
    (by rw [dropDelimited_encProd_encBits]; simp [Protocol.TooLong, sampleProtocol])]
  rw [undelimit_encProd_encBits, dropDelimited_encProd_encBits]
  simp [sRunning, mkState, mkInst, sampleProtocol, idlExposed, effectiveKey]

example :
    (ProbComp.eval (challenger sampleProtocol 0 (some idlExposed)
        (.deliver, encProd encBits encBits ([], [])) sRunning)).map Prod.fst ≠
      (ProbComp.eval (challenger sampleProtocol 0 (some idlDefault)
        (.deliver, encProd encBits encBits ([], [])) sRunning)).map Prod.fst := by
  rw [eval_deliver_exposed_true, eval_deliver_exposed_false]
  intro h
  have hmem : encDeliverReply ⟨[], .finished, bob, some [true, false]⟩ ∈
      (PMF.pure (encDeliverReply ⟨[], .finished, bob, none⟩)).support := by
    rw [← h]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  rw [PMF.mem_support_pure_iff] at hmem
  injection encDeliverReply.injective hmem with _ _ _ hopt
  cases hopt

/-! ### Ruling 13: keyed-connection vs classification-only reading -/

/-- Alternative reading of "previously connected to `peer`": counts only `.connected peer`
instances whose recorded `effectiveKey` is not `none` (`error`). -/
def hasKeyedConnection (s : Challenger) (peer : ℕ) : Bool :=
  s.instances.any fun inst =>
    inst.classification == some (.connected peer) && inst.effectiveKey.isSome

/-- `hasKeyedConnection` and `Challenger.hasConnection` agree in every state where no
`.connected peer` instance holds `error` (`effectiveKey = none`). -/
theorem hasKeyedConnection_eq (s : Challenger) (peer : ℕ)
    (h : ∀ inst ∈ s.instances,
      inst.classification = some (.connected peer) → inst.effectiveKey.isSome) :
    hasKeyedConnection s peer = s.hasConnection peer := by
  simp only [hasKeyedConnection, Challenger.hasConnection]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨inst, hmem, hcls, _⟩
    exact ⟨inst, hmem, hcls⟩
  · rintro ⟨inst, hmem, hcls⟩
    exact ⟨inst, hmem, hcls, h inst hmem hcls⟩

example :
    let s := mkState [alice] []
      [mkInst alice bob .left .finished [] (some (.connected 0)) none]
    hasKeyedConnection s 0 = false ∧ s.hasConnection 0 = true := by
  simp [mkState, mkInst, hasKeyedConnection, Challenger.hasConnection]

/-! ### Ruling 14: refusal and visible state view -/

/-- The portion of `Challenger` state observable through query refusal and query responses: the
registered honest and corrupt identities (in order) and each instance's phase. -/
structure VisibleView where
  /-- Registered honest user identities. -/
  honestIds : List (List Bool)
  /-- Registered corrupt user identities. -/
  corruptIds : List (List Bool)
  /-- Phase of each created instance. -/
  phases : List Phase
  deriving DecidableEq

/-- Project the challenger state to its visible view. -/
def view (s : Challenger) : VisibleView :=
  ⟨s.honest.map (·.id), s.corrupt, s.instances.map (·.phase)⟩

/-- Whether query `q` would hand a protocol algorithm a word longer than the size bound `b`. -/
def overLong (b : ℕ) (q : Op × List Bool) : Bool :=
  match q.1 with
  | .registerHonest => decide (b < q.2.length)
  | .registerCorrupt => decide (b < (undelimit q.2).length) ||
    decide (b < (dropDelimited q.2).length)
  | .init _ => false
  | .deliver => decide (b < (dropDelimited q.2).length)
  | .deliverTTP => decide (b < q.2.length)

/-- The disallowed queries of the book, depending only on `VisibleView` and the query. -/
def viewRefused (v : VisibleView) (q : Op × List Bool) : Bool :=
  match q.1 with
  | .registerHonest => v.honestIds.contains q.2 || v.corruptIds.contains q.2
  | .registerCorrupt => v.honestIds.contains (undelimit q.2)
  | .init _ => !v.honestIds.contains q.2
  | .deliver =>
    match v.phases[(undelimit q.2).length]? with
    | none => true
    | some p => p != .running
  | .deliverTTP => false

/-- Query refusal predicate depending only on the size bound `b`, `VisibleView` and the query. -/
def refused (b : ℕ) (v : VisibleView) (q : Op × List Bool) : Bool :=
  overLong b q || viewRefused v q

private theorem isHonest_iff_mem_view (s : Challenger) (u : List Bool) :
    s.isHonest u = (view s).honestIds.contains u := by
  simp only [Challenger.isHonest, Challenger.findHonest, view]
  suffices ∀ hs : List HonestUser,
      (hs.find? (fun x => x.id == u)).isSome = (hs.map (·.id)).contains u from
    this s.honest
  intro hs
  induction hs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x.id = u
    · simp [hx]
    · have h1 : (x.id == u) = false := beq_false_of_ne hx
      have h2 : (u == x.id) = false := beq_false_of_ne (Ne.symm hx)
      simp only [List.find?_cons, List.map_cons, List.contains_cons, h1, h2, Bool.false_or, ih]

/-- Extract the resulting instance phase from an encoded `DeliverReply` (returning `.running` on
non-reply words). -/
noncomputable def replyPhase (reply : List Bool) : Phase :=
  by classical exact
    if h : ∃ r : DeliverReply, encDeliverReply r = reply then h.choose.phase else .running

@[simp]
private theorem replyPhase_encDeliverReply (r : DeliverReply) :
    replyPhase (encDeliverReply r) = r.phase := by
  classical
  dsimp only [replyPhase]
  split_ifs with h
  · exact congrArg DeliverReply.phase (encDeliverReply.injective h.choose_spec)
  · exact False.elim (h ⟨r, rfl⟩)

/-- Updated `VisibleView` as a pure function of the prior view, the query, and the reply. -/
noncomputable def nextView (b : ℕ) (v : VisibleView) (q : Op × List Bool) (reply : List Bool) :
    VisibleView :=
  if refused b v q then v
  else match q.1 with
  | .registerHonest => ⟨v.honestIds ++ [q.2], v.corruptIds, v.phases⟩
  | .registerCorrupt => ⟨v.honestIds, v.corruptIds ++ [undelimit q.2], v.phases⟩
  | .init _ => ⟨v.honestIds, v.corruptIds, v.phases ++ [.running]⟩
  | .deliver => ⟨v.honestIds, v.corruptIds, v.phases.set (undelimit q.2).length (replyPhase reply)⟩
  | .deliverTTP => v

/-- Every refused query returns `[]` and leaves the challenger state unchanged in both
experiments. -/
theorem challenger_of_refused (P : Protocol) (n : ℕ) (ideal : Option Idealization)
    (q : Op × List Bool) (s : Challenger) (href : refused (P.sizeBound n) (view s) q = true) :
    challenger P n ideal q s = pure ([], s) := by
  obtain ⟨op, req⟩ := q
  simp only [refused, Bool.or_eq_true] at href
  rcases href with hlong | href
  · cases op with
    | registerHonest =>
      have hl : P.TooLong n req := by simpa [overLong, Protocol.TooLong] using hlong
      simp [challenger_registerHonest, hl]
    | registerCorrupt =>
      have hl : P.TooLong n (undelimit req) ∨ P.TooLong n (dropDelimited req) := by
        simpa [overLong, Protocol.TooLong] using hlong
      rw [challenger_registerCorrupt]
      rcases hl with hl | hl <;> simp [hl]
    | init role => simp [overLong] at hlong
    | deliverTTP =>
      have hl : P.TooLong n req := by simpa [overLong, Protocol.TooLong] using hlong
      simp [challenger_deliverTTP, hl]
    | deliver =>
      exact challenger_deliver_of_tooLong P n ideal req s
        (by simpa [overLong, Protocol.TooLong] using hlong)
  cases op with
  | registerHonest =>
    rw [challenger_registerHonest]
    have hreg : s.isRegistered req = true := by
      simpa [Challenger.isRegistered, Challenger.isCorrupt, view, viewRefused,
        isHonest_iff_mem_view] using href
    simp [hreg]
  | registerCorrupt =>
    rw [challenger_registerCorrupt]
    have hhon : s.isHonest (undelimit req) = true := by
      simpa [viewRefused, isHonest_iff_mem_view] using href
    simp [hhon]
  | init role =>
    rw [challenger_init]
    have hnone : s.findHonest req = none := by
      have hnot : s.isHonest req = false := by
        simpa [viewRefused, isHonest_iff_mem_view] using href
      simpa [Challenger.isHonest, Option.isSome_eq_false_iff] using hnot
    simp [hnone]
  | deliverTTP => simp [viewRefused] at href
  | deliver =>
    simp only [viewRefused, view, List.getElem?_map] at href
    cases hget : s.instances[(undelimit req).length]? with
    | none => exact challenger_deliver_of_getElem?_eq_none P n ideal req s hget
    | some inst =>
      rw [hget, Option.map_some] at href
      have hphase : inst.phase ≠ .running := by simpa using href
      exact challenger_deliver_of_not_running P n ideal req s inst hget hphase

/-- The visible view after any supported transition is determined by `view s`, `q`, and the reply
in both experiments. -/
theorem view_of_mem_support (P : Protocol) (n : ℕ) (ideal : Option Idealization)
    (q : Op × List Bool) (s : Challenger) {res : List Bool × Challenger}
    (hres : res ∈ (ProbComp.eval (challenger P n ideal q s)).support) :
    view res.2 = nextView (P.sizeBound n) (view s) q res.1 := by
  by_cases href : refused (P.sizeBound n) (view s) q = true
  · rw [challenger_of_refused P n ideal q s href, ProbComp.eval_pure, PMF.mem_support_pure_iff]
      at hres
    subst hres
    simp [nextView, href]
  · have href' : refused (P.sizeBound n) (view s) q = false := Bool.eq_false_iff.mpr href
    obtain ⟨op, req⟩ := q
    simp only [nextView, href', Bool.false_eq_true, ↓reduceIte]
    simp only [refused, Bool.or_eq_false_iff] at href'
    obtain ⟨hshort, href'⟩ := href'
    cases op with
    | registerHonest =>
      rw [challenger_registerHonest] at hres
      have hreg : s.isRegistered req = false := by
        have hfalse := href'
        simp only [viewRefused, view, Bool.or_eq_false_iff] at hfalse
        rw [Challenger.isRegistered, Challenger.isCorrupt, isHonest_iff_mem_view]
        exact Bool.or_eq_false_iff.mpr ⟨hfalse.1, hfalse.2⟩
      have hlong : ¬ P.TooLong n req := by
        simp only [overLong, decide_eq_false_iff_not] at hshort
        exact hshort
      simp only [hreg, hlong, Bool.false_eq_true, or_self, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
      obtain ⟨out, _, rfl⟩ := hres
      simp [view]
    | registerCorrupt =>
      rw [challenger_registerCorrupt] at hres
      have hhon : s.isHonest (undelimit req) = false := by
        simpa [viewRefused, isHonest_iff_mem_view] using href'
      simp only [overLong, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hshort
      have hl1 : ¬ P.TooLong n (undelimit req) := hshort.1
      have hl2 : ¬ P.TooLong n (dropDelimited req) := hshort.2
      simp only [hhon, hl1, hl2, Bool.false_eq_true, or_self, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
      obtain ⟨out, _, rfl⟩ := hres
      simp [view]
    | init role =>
      rw [challenger_init] at hres
      have hhon : s.isHonest req = true := by
        simpa [viewRefused, isHonest_iff_mem_view] using href'
      cases hfind : s.findHonest req with
      | none => simp [Challenger.isHonest, hfind] at hhon
      | some u =>
        simp only [hfind, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        subst hres
        simp [view]
    | deliverTTP =>
      have hlong : ¬ P.TooLong n req := by
        simp only [overLong, decide_eq_false_iff_not] at hshort
        exact hshort
      simp only [challenger_deliverTTP, hlong, ↓reduceIte] at hres
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hres
      obtain ⟨out, _, rfl⟩ := hres
      simp [view]
    | deliver =>
      simp only [viewRefused, view, List.getElem?_map] at href'
      have hlen : ¬ P.TooLong n (dropDelimited req) := by
        simp only [overLong, decide_eq_false_iff_not] at hshort
        exact hshort
      cases hget : s.instances[(undelimit req).length]? with
      | none => simp [hget] at href'
      | some inst =>
        rw [hget, Option.map_some] at href'
        have hrun : inst.phase = .running := by simpa using href'
        rw [challenger_deliver_of_running P n ideal req s inst hget hrun hlen] at hres
        simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hres
        obtain ⟨out, _, hout⟩ := hres
        by_cases hfin : out.phase = .finished
        · cases ideal with
          | none =>
            simp only [hfin, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
            subst hout
            simp only [view, List.map_set, replyPhase_encDeliverReply]
          | some idl =>
            simp only [hfin, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hout
            obtain ⟨esk, _, rfl⟩ := hout
            simp only [view, List.map_set, replyPhase_encDeliverReply, List.set_set]
        · simp only [hfin, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
          subst hout
          simp only [view, List.map_set, replyPhase_encDeliverReply]

/-! ### The size bound excludes unbounded TTP work -/

/-- No `Protocol` has the online TTP step that doubles its state on every call (`s ↦ true :: (s ++
s)`, replying with `s`), although each such call is polynomial time in its input: on a state longer
than `sizeBound 0`, it grows by more than the bound allows. -/
theorem ttpStep_ne_doubling (P : Protocol) :
    P.ttpStep ≠ fun input => pure ⟨true :: (input.ttp ++ input.ttp), input.ttp⟩ := by
  intro h
  let s := List.replicate (P.sizeBound 0 + 1) true
  have hgrow := P.ttpStep_ttp_length ⟨0, s, [], []⟩ ⟨true :: (s ++ s), s⟩
    (by rw [h]; exact (PMF.mem_support_pure_iff _ _).mpr rfl)
  simp only [List.length_cons, List.length_append, s, List.length_replicate] at hgrow
  omega

/-- A protocol whose online TTP echoes each request, with size bound `n` and sessions that
abort. Each of its calls is polynomial time in its input. -/
private def echoTTPProtocol : Protocol where
  keyLength := fun _ => 0
  ttpInit := fun _ => pure []
  registerHonest := fun input => pure ⟨input.ttp, []⟩
  registerCorrupt := fun input => pure ⟨input.ttp, []⟩
  ttpStep := fun input => pure ⟨input.ttp, input.message⟩
  step := fun _ => pure ⟨[], [], .aborted, [], []⟩
  keyLength_polyTime := by ppt
  ttpInit_ppt := by ppt
  registerHonest_ppt := by ppt
  registerCorrupt_ppt := by ppt
  ttpStep_ppt := by ppt
  step_ppt := by ppt
  key_length := fun _ _ hout hfin => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    cases hfin
  sizeBound := fun n => n
  sizeBound_polyTime := by ppt
  registerHonest_ttp_length := fun _ _ hout => by simp_all
  registerHonest_output_length := fun _ _ hout => by simp_all
  registerCorrupt_ttp_length := fun _ _ hout => by simp_all
  ttpStep_ttp_length := fun _ _ hout => by simp_all
  step_state_length := fun _ _ hout => by simp_all

/-- The echoing TTP cannot be made to return an arbitrarily long reply: the challenger refuses a
request longer than `sizeBound n = n`, so every reply to `.deliverTTP` has at most `n` bits. -/
theorem deliverTTP_reply_length_le_echoTTPProtocol (n : ℕ) (ideal : Option Idealization)
    (req : List Bool) (s : Challenger) :
    ∀ res ∈ (ProbComp.eval (challenger echoTTPProtocol n ideal (.deliverTTP, req) s)).support,
      res.1.length ≤ n := by
  intro res hres
  rw [challenger_deliverTTP] at hres
  by_cases hlong : echoTTPProtocol.TooLong n req
  · simp only [hlong, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    simp
  · simp only [hlong, ↓reduceIte] at hres
    simp only [echoTTPProtocol, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      PMF.mem_support_pure_iff] at hres
    subst hres
    simpa [Protocol.TooLong, echoTTPProtocol] using hlong

end CslibFrontierTests.Crypto.AuthenticatedKeyExchangeModel

end AuthenticatedKeyExchangeModelSection

/-! ## ConcreteAuthenticatedKeyExchange -/

section ConcreteAuthenticatedKeyExchangeSection

namespace CslibFrontierTests.Crypto.ConcreteAuthenticatedKeyExchange

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.AKE Turing.MultiTapeTM
open scoped NNReal

/-- Build a `Protocol` with trivial TTP state from `keyLength`, `sizeBound`, `step`, and their
PPT and bounded-state proofs. -/
private def mkTrivialProtocol (kl sb : ℕ → ℕ) (step : StepInput → ProbComp StepOutput)
    (hkl : ComputableInPolyTime kl encUnary encUnary)
    (hsb : ComputableInPolyTime sb encUnary encUnary)
    (hs : IsPPTOn encStepInput encStepOutput step)
    (hk : ∀ input, ∀ out ∈ (ProbComp.eval (step input)).support,
      out.phase = .finished → out.key.length = kl input.parameter)
    (hst : ∀ input, ∀ out ∈ (ProbComp.eval (step input)).support,
      out.state.length ≤ sb input.parameter) : Protocol where
  keyLength := kl
  ttpInit := fun _ => pure []
  registerHonest := fun input => pure ⟨input.ttp, []⟩
  registerCorrupt := fun input => pure ⟨input.ttp, []⟩
  ttpStep := fun input => pure ⟨input.ttp, []⟩
  step := step
  keyLength_polyTime := hkl
  ttpInit_ppt := by ppt
  registerHonest_ppt := by ppt
  registerCorrupt_ppt := by ppt
  ttpStep_ppt := by ppt
  step_ppt := hs
  key_length := hk
  sizeBound := sb
  sizeBound_polyTime := hsb
  registerHonest_ttp_length := fun _ _ hout => by simp_all
  registerHonest_output_length := fun _ _ hout => by simp_all
  registerCorrupt_ttp_length := fun _ _ hout => by simp_all
  ttpStep_ttp_length := fun _ _ hout => by simp_all
  step_state_length := hst

/-- Degenerate self-partnered witness protocol (`out.partner = input.user`) deriving uniform
`n`-bit session keys. -/
private noncomputable def freshSelfProtocol : Protocol :=
  mkTrivialProtocol id (fun _ => 1)
    (fun input => do
      let key ← BitString.sampleList input.parameter
      pure ⟨[], [], .finished, input.user, key⟩)
    (by ppt) (by ppt) (by ppt)
    (fun input out hout _ => by
      simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hout
      obtain ⟨k, hk, rfl⟩ := hout
      exact BitString.length_of_mem_support_uniformList hk)
    (fun _ out hout => by
      simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hout
      obtain ⟨_, _, rfl⟩ := hout
      simp)

private theorem freshSelf_outputsFreshUserKey (n : ℕ) :
    freshSelfProtocol.OutputsFreshUserKey n := by
  intro input hadm
  right
  refine ⟨[], [], ?_⟩
  simp [freshSelfProtocol, mkTrivialProtocol, hadm.parameter_eq, BitString.eval_sampleList]

private theorem freshSelf_concrete_and_asymptotic :
    freshSelfProtocol.StaticallySecureWithin (fun _ _ => .fresh)
        (Game.WithinTimeAndQueries encBool) (fun _ _ => 0) ∧
      freshSelfProtocol.StaticallySecure := by
  refine ⟨staticallySecureWithin_zero_of_freshUserKey freshSelfProtocol
      freshSelf_outputsFreshUserKey (Game.WithinTimeAndQueries encBool), ?_⟩
  exact freshSelfProtocol.staticallySecure_of_queryBounded (fun _ _ => .fresh)
    (ComputableInPolyTime.const _)
    (staticallySecureWithin_zero_of_freshUserKey freshSelfProtocol
      freshSelf_outputsFreshUserKey Game.WithinQueries)
    (fun _ _ => negligible_zero)

private def tooLongLeakProtocol : Protocol :=
  mkTrivialProtocol (fun _ => 1) (fun _ => 0)
    (fun input =>
      if 0 < input.message.length then pure ⟨[], [], .finished, input.user, [false]⟩
      else pure ⟨[], [], .aborted, [], []⟩)
    (by ppt) (by ppt) (by ppt)
    (fun _ out hout hfin => by
      split_ifs at hout
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
        subst hout; rfl
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
        subst hout; cases hfin)
    (fun _ out hout => by split_ifs at hout <;> simp_all)

private def unguardedAbortTwin : Protocol :=
  mkTrivialProtocol (fun _ => 2) (fun _ => 0)
    (fun input =>
      if 0 < input.message.length then pure ⟨[], [], .finished, [false], [true, true]⟩
      else pure ⟨[], [], .aborted, [], []⟩)
    (by ppt) (by ppt) (by ppt)
    (fun _ out hout hfin => by
      split_ifs at hout
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
        subst hout; rfl
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
        subst hout; cases hfin)
    (fun _ out hout => by split_ifs at hout <;> simp_all)

private theorem tooLongLeak_eq_twin_run_and_secure (ideal : Option Idealization) (n : ℕ)
    (adv : Adversary) (idl : ℕ → Idealization) :
    ProbComp.eval (tooLongLeakProtocol.run ideal adv n) =
        ProbComp.eval (unguardedAbortTwin.run ideal adv n) ∧
      tooLongLeakProtocol.IdealSecureWithin idl (Game.WithinTimeAndQueries encBool)
        (fun _ _ => 0) ∧
      ProbComp.eval (tooLongLeakProtocol.step ⟨0, [], [], .left, [], [false]⟩) ≠
        ProbComp.eval (unguardedAbortTwin.step ⟨0, [], [], .left, [], [false]⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · refine eval_run_eq_of_step_eq_admissible tooLongLeakProtocol unguardedAbortTwin ideal n rfl rfl
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun input hadm => ?_) adv
    have hlen : ¬ (0 < input.message.length) := by
      simpa [tooLongLeakProtocol, mkTrivialProtocol, Protocol.TooLong] using
        hadm.not_tooLong_message
    simp [tooLongLeakProtocol, unguardedAbortTwin, mkTrivialProtocol, hlen]
  · refine idealSecureWithin_zero_of_no_finished_admissible tooLongLeakProtocol idl ?_ _
    intro k input hadm out hout
    have hlen : ¬ (0 < input.message.length) := by
      simpa [tooLongLeakProtocol, mkTrivialProtocol, Protocol.TooLong] using
        hadm.not_tooLong_message
    simp only [tooLongLeakProtocol, mkTrivialProtocol, hlen, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hout
    subst hout; decide
  · intro heq
    have hmem : (⟨[], [], .finished, [], [false]⟩ : StepOutput) ∈
        (ProbComp.eval (tooLongLeakProtocol.step ⟨0, [], [], .left, [], [false]⟩)).support := by
      simp [tooLongLeakProtocol, mkTrivialProtocol]
    rw [heq] at hmem
    simp [unguardedAbortTwin, mkTrivialProtocol] at hmem

private def singletonZeroProtocol : Protocol :=
  mkTrivialProtocol (fun _ => 0) (fun _ => 1)
    (fun input => pure ⟨[], [], .finished, input.user, []⟩)
    (by ppt) (by ppt) (by ppt)
    (fun _ out hout _ => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout; rfl)
    (fun _ out hout => by simp_all)

private theorem singletonZero_staticAdvantage_eq_zero (adv : Adversary) (n : ℕ) :
    singletonZeroProtocol.staticAdvantage (fun _ _ => .fresh) adv n = 0 := by
  refine staticAdvantage_fresh_eq_zero_of_keyLength_zero singletonZeroProtocol n rfl ?_ adv
  intro input _ out hout _
  simp only [singletonZeroProtocol, mkTrivialProtocol, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hout
  subst hout; rfl

private def unregEchoProtocol : Protocol :=
  mkTrivialProtocol (fun _ => 1) (fun _ => 1)
    (fun _ => pure ⟨[], [], .finished, [true], [false]⟩)
    (by ppt) (by ppt) (by ppt)
    (fun _ out hout _ => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout; rfl)
    (fun _ out hout => by simp_all)

private theorem unregEcho_step_char (n : ℕ) :
    ∀ ttp ∈ (ProbComp.eval (unregEchoProtocol.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (unregEchoProtocol.registerHonest ⟨n, ttp, [], []⟩)).support,
      ∀ out ∈ (ProbComp.eval (unregEchoProtocol.step ⟨n, [], rh.output, .left, [], []⟩)).support,
        out.phase = .finished ∧ out.message = [] ∧ out.partner = [true] := by
  intro ttp _ rh _ out hout
  simp only [unregEchoProtocol, mkTrivialProtocol, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hout
  subst hout
  exact ⟨rfl, rfl, rfl⟩

private theorem unregEcho_breaks_concrete_and_asymptotic (pf : PartnerFunction) :
    (¬ unregEchoProtocol.StaticallySecureWithin pf Game.WithinQueries (fun _ _ => 1 / 2)) ∧
      (¬ unregEchoProtocol.StaticallySecureWithin pf (Game.WithinTimeAndQueries encBool)
        (fun _ _ => 1 / 2)) ∧
      ¬ unregEchoProtocol.StaticallySecure := by
  have hwithinQ :
      ¬ unregEchoProtocol.StaticallySecureWithin pf Game.WithinQueries (fun _ _ => 1 / 2) :=
    not_staticallySecureWithin_of_unregisteredPartner unregEchoProtocol pf 0 3 [] [true] [] []
      (by simp [unregEchoProtocol, mkTrivialProtocol, Protocol.TooLong])
      (by simp [unregEchoProtocol, mkTrivialProtocol, Protocol.TooLong])
      (by decide) (unregEcho_step_char 0) (withinQueries_singleDeliverAdv _ _ _ _ _) (by norm_num)
  have hwithinTQ :
      ¬ unregEchoProtocol.StaticallySecureWithin pf (Game.WithinTimeAndQueries encBool)
        (fun _ _ => 1 / 2) := by
    let adv := singleDeliverErrorAdv [] [] [true] []
    have hppt : IsOraclePPT encBool adv :=
      isOraclePPT_singleDeliverAdv [] [] _ _ (ComputableInPolyTime.const _) (by ppt)
    rw [isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries] at hppt
    obtain ⟨T₀, _, _, _, hc, _⟩ := hppt
    exact not_staticallySecureWithin_of_unregisteredPartner unregEchoProtocol pf 0 (T₀ 0 0, 3)
      [] [true] [] []
      (by simp [unregEchoProtocol, mkTrivialProtocol, Protocol.TooLong])
      (by simp [unregEchoProtocol, mkTrivialProtocol, Protocol.TooLong])
      (by decide) (unregEcho_step_char 0)
      ⟨Game.withinOracleTime_iff.mpr ⟨T₀, le_rfl, hc⟩, withinQueries_singleDeliverAdv _ _ _ _ _⟩
      (by norm_num)
  have hasym : ¬ unregEchoProtocol.StaticallySecure := by
    refine not_staticallySecure_of_unregisteredPartner unregEchoProtocol [] [true] [] [] (by decide)
      (Filter.Frequently.of_forall fun n =>
        ⟨by simp [unregEchoProtocol, mkTrivialProtocol, Protocol.TooLong],
          by simp [unregEchoProtocol, mkTrivialProtocol, Protocol.TooLong],
          unregEcho_step_char n⟩)
  exact ⟨hwithinQ, hwithinTQ, hasym⟩

private def zeroKeyProtocol : Protocol :=
  mkTrivialProtocol id (fun _ => 1)
    (fun input => pure ⟨[], [], .finished, input.user, List.replicate input.parameter false⟩)
    (by ppt) (by ppt) (by ppt)
    (fun _ out hout _ => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout; simp)
    (fun _ out hout => by simp_all)

private theorem zeroKey_step_char (n : ℕ) :
    ∀ ttp ∈ (ProbComp.eval (zeroKeyProtocol.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (zeroKeyProtocol.registerHonest ⟨n, ttp, [], []⟩)).support,
      ∀ out ∈ (ProbComp.eval (zeroKeyProtocol.step ⟨n, [], rh.output, .left, [], []⟩)).support,
        out.phase = .finished ∧ out.message = [] ∧ out.partner = [] ∧
          out.key = List.replicate n false := by
  intro ttp _ rh _ out hout
  simp only [zeroKeyProtocol, mkTrivialProtocol, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hout
  subst hout
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem zeroKey_two_queries_vs_three (idl : ℕ → Idealization) :
    zeroKeyProtocol.IdealSecureWithin idl (fun n (_ : Unit) adv => Game.WithinQueries n 2 adv)
        (fun _ _ => 0) ∧
      Game.WithinQueries 1 3 (singleDeliverPredictAdv [] [] [] [] (fun _ => [false])) ∧
      zeroKeyProtocol.staticAdvantage (fun _ _ => .fresh)
        (singleDeliverPredictAdv [] [] [] [] (fun _ => [false])) 1 = 1 / 2 := by
  refine ⟨idealSecureWithin_two_queries zeroKeyProtocol idl,
    withinQueries_singleDeliverAdv _ _ _ _ 1, ?_⟩
  have h := staticAdvantage_singleDeliver_predictableKey_fresh_eq zeroKeyProtocol 1
    (fun _ _ => .fresh) [] [] [] [false]
    (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
    (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
    (zeroKey_step_char 1) rfl
  rw [h]
  simp only [zeroKeyProtocol, mkTrivialProtocol, id_eq]
  apply NNReal.eq
  rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
  norm_num

private theorem zeroKey_adv_zero_and_two :
    zeroKeyProtocol.staticAdvantage (fun _ _ => .fresh)
        (singleDeliverPredictAdv [] [] [] [] (fun _ => [])) 0 = 0 ∧
      zeroKeyProtocol.staticAdvantage (fun _ _ => .fresh)
        (singleDeliverPredictAdv [] [] [] [] (fun _ => [false, false])) 2 = 3 / 4 := by
  refine ⟨?_, ?_⟩
  · have h := staticAdvantage_singleDeliver_predictableKey_fresh_eq zeroKeyProtocol 0
      (fun _ _ => .fresh) [] [] [] []
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
      (zeroKey_step_char 0) rfl
    simpa [zeroKeyProtocol, mkTrivialProtocol] using h
  · have h := staticAdvantage_singleDeliver_predictableKey_fresh_eq zeroKeyProtocol 2
      (fun _ _ => .fresh) [] [] [] [false, false]
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
      (zeroKey_step_char 2) rfl
    rw [h]
    simp only [zeroKeyProtocol, mkTrivialProtocol, id_eq]
    apply NNReal.eq
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    norm_num

private theorem zeroKey_breaks_and_exposed (pf : PartnerFunction) :
    (¬ zeroKeyProtocol.StaticallySecureWithin pf Game.WithinQueries (fun _ _ => 1 / 4)) ∧
      (¬ zeroKeyProtocol.StaticallySecure) ∧
      (zeroKeyProtocol.IdealSecureWithin
        (fun _ => { partner := fun _ => .vulnerable, exposed := fun _ _ => true })
        (Game.WithinTimeAndQueries encBool) (fun _ _ => 0)) ∧
      zeroKeyProtocol.idealAdvantage
        (fun _ => { partner := fun _ => .vulnerable, exposed := fun _ _ => false })
        (singleDeliverErrorAdv [] [] [] []) 1 = 1 := by
  refine ⟨?_, ?_, idealSecureWithin_vulnerable_exposed zeroKeyProtocol _, ?_⟩
  · refine not_staticallySecureWithin_of_predictableKey zeroKeyProtocol pf 1 3 [] [] [] []
      (fun m => List.replicate m false)
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
      (zeroKey_step_char 1) (withinQueries_singleDeliverAdv _ _ _ _ _) ?_
    have hlt : (1 / 4 : ℝ≥0) < 1 - (2 ^ 1 : ℝ≥0)⁻¹ := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by norm_num)]
      norm_num
    simpa [zeroKeyProtocol, mkTrivialProtocol] using hlt
  · refine not_staticallySecure_of_predictableKey zeroKeyProtocol [] [] [] []
      (fun m => List.replicate m false) (by ppt)
      ((Filter.eventually_atTop.mpr ⟨1, fun n hn => ⟨hn,
        by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong],
        by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong],
        zeroKey_step_char n⟩⟩).frequently)
  · refine idealAdvantage_vulnerable_unexposed_eq_one zeroKeyProtocol 1 [] [] [] []
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong]) ?_
    intro ttp htt rh hrh out hout
    obtain ⟨hfin, hmsgOut, hpart, _⟩ := zeroKey_step_char 1 ttp htt rh hrh out hout
    exact ⟨hfin, hmsgOut, hpart⟩

end CslibFrontierTests.Crypto.ConcreteAuthenticatedKeyExchange

end ConcreteAuthenticatedKeyExchangeSection

/-! ## ConcreteSecurity -/

section ConcreteSecuritySection

namespace Cslib.Tests.ConcreteSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Interactive Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Closed halting `ComputesInTimeOn`, monotonicity, and `IsPPTOn` round-trip -/

/-- Sample two fair bits sequentially via `ProbComp` bind and return the second. -/
noncomputable def twoStageCoin (_ : List Bool) : ProbComp Bool := do
  let _ ← ProbComp.uniform Bool
  ProbComp.uniform Bool

/-- `twoStageCoin` is genuinely randomized: it outputs `true` with exact probability `1 / 2`. -/
theorem eval_twoStageCoin_true (w : List Bool) :
    ProbComp.eval (twoStageCoin w) true = (2 : ℝ≥0∞)⁻¹ := by
  simp only [twoStageCoin, ProbComp.eval_bind, ProbComp.eval_uniform,
    PMF.bind_apply, tsum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]

/-- Explicit halting realization of `twoStageCoin` in `7` steps (`2 * 1 + 1 + 4`) via
`ComputesInTimeOn.bind` on two `1`-step `uniform_bool` realizations. -/
theorem computesInTimeOn_twoStageCoin :
    ComputesInTimeOn encBits encBool (fun _ => 7) twoStageCoin :=
  ((ComputesInTimeOn.uniform_bool encBits).bind
    (ComputesInTimeOn.uniform_bool encBool) fun _ _ _ => le_rfl).mono fun _ => le_rfl

/-- Unconditional monotonicity to an input-dependent schedule and round-trip equivalence with
`IsPPTOn` on `twoStageCoin`. -/
theorem isPPTOn_twoStageCoin_roundTrip :
    IsPPTOn encBits encBool twoStageCoin ∧
      ∃ t, PolyBounded (fun w : List Bool => w.length) t ∧
        ComputesInTimeOn encBits encBool (fun w => t w + w.length + 7) twoStageCoin := by
  have hppt : IsPPTOn encBits encBool twoStageCoin :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mpr
      ⟨fun _ => 7, PolyBounded.const 7, computesInTimeOn_twoStageCoin⟩
  obtain ⟨t, ht, hrt⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hppt
  exact ⟨hppt, t, ht, hrt.mono fun w => by omega⟩

/-! ### 2. Open halting `ComputesOracleInTimeOn` & `ComputesOracleInTimeAndQueriesOn` -/

/-- Submit `q` on channel `()` and read at most `limit` reply bits, given
`encProd encBits encUnary`. -/
def probePrefix (req : List Bool × ℕ) : FunctionOracleComp Unit (List Bool) :=
  List.take req.2 <$> ProbOracleComp.query ((), req.1)

/-- `probePrefix` runs in `4 * |q| + 2 * limit + 6` halting steps while making at most `1` query
(`1 < 4 * |q| + 2 * limit + 6` for every input). -/
theorem computesOracleInTimeAndQueriesOn_probePrefix :
    ComputesOracleInTimeAndQueriesOn (encProd encBits encUnary) encBits
      (fun req => 4 * req.1.length + 2 * req.2 + 6) (fun _ => 1) probePrefix := by
  refine ⟨ComputesOracleInTimeOn.query_take_pair (), fun req => ?_⟩
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- Stateful execution check: against an oracle that echoes `req.reverse` and increments a call
counter, `probePrefix ([true, false, true], 2)` returns `[true, false]` with final counter `1`. -/
theorem runWith_probePrefix_stateful :
    ProbOracleComp.runWith
      (fun (_op, payload) (count : ℕ) => PMF.pure (payload.reverse, count + 1))
      (probePrefix ([true, false, true], 2)) 0 =
      PMF.pure ([true, false], 1) := by
  simp [probePrefix, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]

/-- Round-trip `probePrefix` through
`isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn`. -/
theorem isOraclePPTOn_probePrefix_roundTrip :
    IsOraclePPTOn (encProd encBits encUnary) encBits probePrefix := by
  refine isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mpr
    ⟨fun req => 4 * req.1.length + 2 * req.2 + 6, ?_,
      computesOracleInTimeAndQueriesOn_probePrefix.1⟩
  refine PolyBounded.of_forall_le 6 1 fun req => ?_
  simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate, pow_one]
  omega

/-! ### 3. Concrete `(t, q, ε)` game security, reduction composition, and asymptotic bridge -/

/-- Oracle handler that outputs `[true]` with probability `2 ^ (-n)` (when `n` fresh fair bits are
all `true`) and `[false]` otherwise. -/
noncomputable def rareOracle (n : ℕ) : Unit × List Bool → StateT Unit PMF (List Bool) :=
  fun _ s => (PMF.uniformOfFintype (Fin n → Bool)).map fun coins =>
    ([decide (coins = fun _ => true)], s)

/-- Reference oracle handler that always outputs `[false]`. -/
noncomputable def nullOracle : Unit × List Bool → StateT Unit PMF (List Bool) :=
  fun _ s => PMF.pure ([false], s)

/-- Concrete experiment running `adversary n []` against `rareOracle n`. -/
noncomputable def rareGame (adversary : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ) :
    Game :=
  (ProbOracleComp.runWith (rareOracle n) (adversary n []) ()).map Prod.fst

/-- Reference experiment running `adversary n []` against `nullOracle`. -/
noncomputable def nullGame (adversary : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ) :
    Game :=
  (ProbOracleComp.runWith nullOracle (adversary n []) ()).map Prod.fst

private theorem closeTo_rareOracle_nullOracle (n : ℕ) (req : Unit × List Bool) (s : Unit) :
    CloseTo (rareOracle n req s) (nullOracle req s) (((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0∞) := by
  have h1 : rareOracle n req s = (PMF.uniformOfFintype (Fin n → Bool)).bind
      (fun coins => PMF.pure ([decide (coins = fun _ => true)], s)) := rfl
  have h2 : nullOracle req s = (PMF.uniformOfFintype (Fin n → Bool)).bind
      (fun _ => PMF.pure ([false], s)) := by
    simp [nullOracle]
  rw [h1, h2]
  refine (CloseTo.bind_of_eq_on (PMF.uniformOfFintype (Fin n → Bool)) _ _
      {fun _ => true} ?_).mono ?_
  · intro coins _ hne
    have hfalse : decide (coins = fun _ => true) = false := decide_eq_false hne
    rw [hfalse]
  · rw [PMF.toOuterMeasure_apply_singleton]
    simp [PMF.uniformOfFintype_apply]

private theorem closeTo_rareGame_nullGame {n Q : ℕ}
    {adversary : ℕ → List Bool → FunctionOracleComp Unit Bool}
    (hq : (adversary n []).IsQueryBounded Q) :
    CloseTo (rareGame adversary n) (nullGame adversary n)
      ((Q * ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hrun := ProbOracleComp.closeTo_runWith_of_isQueryBounded
    (closeTo_rareOracle_nullOracle n) hq ()
  have hcast : (Q : ℝ≥0∞) * (((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0∞) =
      ((Q * ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simp [ENNReal.coe_mul, ENNReal.coe_inv]
  rw [hcast] at hrun
  exact hrun.map Prod.fst

/-- Concrete `(t, q, q / 2 ^ n)` security of `rareGame` vs `nullGame`. -/
theorem indistinguishableWithin_rareGame_nullGame :
    Game.IndistinguishableWithin rareGame nullGame (Game.WithinTimeAndQueries encBool)
      (fun n r => r.2 * ((2 : ℝ≥0) ^ n)⁻¹) := by
  intro n r adversary ⟨_, hq⟩
  exact Game.closeTo_iff_advantage_le.mp (closeTo_rareGame_nullGame hq)

/-- Non-vacuity and sharpness: a concrete `1`-query distinguisher achieves exact advantage
`((2 : ℝ≥0) ^ n)⁻¹` between `rareGame` and `nullGame` at every parameter `n` (e.g. `1 / 4` at
`n = 2`). -/
def oneQueryDistinguisher : ℕ → List Bool → FunctionOracleComp Unit Bool :=
  fun _ _ => do
    let reply ← List.take 1 <$> ProbOracleComp.query ((), [])
    pure (reply.headD false)

theorem advantage_oneQueryDistinguisher (n : ℕ) :
    Game.advantage (rareGame oneQueryDistinguisher n) (nullGame oneQueryDistinguisher n) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  have hnull : nullGame oneQueryDistinguisher n = PMF.pure false := by
    simp [nullGame, nullOracle, oneQueryDistinguisher, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query]
  have hrare_true : rareGame oneQueryDistinguisher n true = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    have hrare : rareGame oneQueryDistinguisher n =
        (PMF.uniformOfFintype (Fin n → Bool)).map
          (fun coins => decide (coins = fun _ => true)) := by
      simp [rareGame, rareOracle, oneQueryDistinguisher, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, PMF.map_comp, Function.comp_def]
    rw [hrare, PMF.map_apply]
    simp [PMF.uniformOfFintype_apply]
  rw [hnull, Game.advantage_pure_false, Game.succProbability, hrare_true]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]

/-- Target game pair whose output bit is complemented relative to `rareGame` / `nullGame`, used to
check concrete `(t, q) ↦ (t', q')` reduction composition. -/
noncomputable def compRareGame (adversary : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ) :
    Game :=
  (rareGame adversary n).map Bool.not

noncomputable def compNullGame (adversary : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ) :
    Game :=
  (nullGame adversary n).map Bool.not

/-- Concrete reduction negating the target adversary's Boolean output. -/
def negateAdversary (adversary : ℕ → List Bool → FunctionOracleComp Unit Bool) :
    ℕ → List Bool → FunctionOracleComp Unit Bool :=
  fun n aux => Bool.not <$> adversary n aux

/-- Using `ComputesOracleInTimeOn.map` and `Game.IndistinguishableWithin.of_reduction`, a concrete
`(t, q)` adversary for `(compRareGame, compNullGame)` reduces to a `(2 * t + cNot + 4, q)` adversary
for `(rareGame, nullGame)` with multiplicative loss `1` and additive error `0`. -/
theorem indistinguishableWithin_compRareGame_compNullGame :
    Game.IndistinguishableWithin compRareGame compNullGame (Game.WithinTimeAndQueries encBool)
      (fun n r => r.2 * ((2 : ℝ≥0) ^ n)⁻¹) := by
  obtain ⟨cNot, hNot⟩ :=
    computableInTimeAndSpace_of_finite (encIn := encBool) (encOut := encBool) Bool.not
  have hred := indistinguishableWithin_rareGame_nullGame.of_reduction
    (target1 := compRareGame) (target2 := compNullGame)
    (TargetWithin := Game.WithinTimeAndQueries encBool)
    negateAdversary (fun _ r => (2 * r.1 + cNot + 4, r.2)) (fun _ _ => 1) (fun _ _ => 0)
    (fun n r adversary ⟨ht, hq⟩ => by
      obtain ⟨T, hle, hT⟩ := Game.withinOracleTime_iff.mp ht
      have hmap : ComputesOracleInTime encBool (fun n' m' => 2 * T n' m' + cNot + 4)
          (negateAdversary adversary) :=
        hT.on.map hNot fun _ _ _ _ _ _ _ => le_rfl
      refine ⟨Game.withinOracleTime_iff.mpr ⟨_, by omega, hmap⟩, ?_⟩
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hq)
    (fun n r adversary _ => by
      have heq1 : rareGame (negateAdversary adversary) n = compRareGame adversary n := by
        simp [rareGame, compRareGame, negateAdversary, ProbOracleComp.runWith_map, PMF.map_comp,
          Function.comp_def]
      have heq2 : nullGame (negateAdversary adversary) n = compNullGame adversary n := by
        simp [nullGame, compNullGame, negateAdversary, ProbOracleComp.runWith_map, PMF.map_comp,
          Function.comp_def]
      rw [heq1, heq2]
      simp)
  exact hred.mono fun n r => by simp

/-- Derive asymptotic `IsOraclePPT` indistinguishability of `(compRareGame, compNullGame)` directly
from its concrete query bound via `Game.Indistinguishable.of_queryBounded`. -/
theorem indistinguishable_compRareGame_compNullGame :
    Game.Indistinguishable compRareGame compNullGame (IsOraclePPT encBool) := by
  refine Game.Indistinguishable.of_queryBounded (fun n q => q * ((2 : ℝ≥0) ^ n)⁻¹)
    (fun n Q adversary hq =>
      Game.advantage_map_le_of_closeTo (closeTo_rareGame_nullGame hq) Bool.not)
    fun Q hQ => ?_
  have hgeom : Negligible fun n => ((2 : ℝ≥0) ^ n)⁻¹ := by
    simpa only [inv_pow] using negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)
  exact hgeom.polynomiallyBounded_mul hQ

/-! ### Finite-control `WithinControlTimeUpTo` and unbounded-control collapse -/

/-- Non-interactive rare-bit game feeding `[decide (coins = allTrue)]` to `adversary n`. -/
private noncomputable def rareBitSampleGame
    (adversary : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin n → Bool)).bind fun coins =>
    ProbComp.eval (adversary n [decide (coins = fun _ => true)])

/-- Non-interactive reference game feeding `[false]` to `adversary n`. -/
private noncomputable def nullBitSampleGame
    (adversary : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (adversary n [false])

/-- Positive witness: `WithinControlTimeUpTo` bounds `(rareBitSampleGame, nullBitSampleGame)` by
`2 ^ (-n)` and recovers asymptotic `IsPPT` security via
`indistinguishable_of_withinControlTimeUpTo`, while a concrete input-reading finite-control
distinguisher achieves exact advantage `2 ^ (-n)`. -/
theorem withinControlTimeUpTo_rareBitSample_witness :
    Game.IndistinguishableWithin rareBitSampleGame nullBitSampleGame
      (Game.WithinControlTimeUpTo encBool (fun _ => 1)) (fun n _ => ((2 : ℝ≥0) ^ n)⁻¹) ∧
    Game.Indistinguishable rareBitSampleGame nullBitSampleGame (IsPPT encBool) ∧
    ∃ D : ℕ → List Bool → ProbComp Bool,
      (∃ budget : ℕ → StageControlBudget,
        StageControlBudget.IsPolynomial budget ∧
        ∀ n, Game.WithinControlTimeUpTo encBool (fun _ => 1) n (budget n) D) ∧
      ∀ n, Game.advantage (rareBitSampleGame D n) (nullBitSampleGame D n) =
        ((2 : ℝ≥0) ^ n)⁻¹ := by
  have hwithin : Game.IndistinguishableWithin rareBitSampleGame nullBitSampleGame
      (Game.WithinControlTimeUpTo encBool (fun _ => 1)) (fun n _ => ((2 : ℝ≥0) ^ n)⁻¹) := by
    intro n _ adversary _
    have hcl : CloseTo (rareBitSampleGame adversary n) (nullBitSampleGame adversary n)
        ((((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      have hnull : nullBitSampleGame adversary n =
          (PMF.uniformOfFintype (Fin n → Bool)).bind fun _ => ProbComp.eval (adversary n [false]) :=
        (PMF.bind_const _ _).symm
      rw [hnull]
      refine (CloseTo.bind_of_eq_on (PMF.uniformOfFintype (Fin n → Bool)) _ _ {fun _ => true}
        (fun coins _ hne => by
          have hne' : coins ≠ fun _ => true := hne
          rw [decide_eq_false hne'])).mono ?_
      rw [PMF.toOuterMeasure_apply_singleton]
      simp [PMF.uniformOfFintype_apply]
    exact Game.closeTo_iff_advantage_le.mp hcl
  have hasym : Game.Indistinguishable rareBitSampleGame nullBitSampleGame (IsPPT encBool) :=
    Game.indistinguishable_of_withinControlTimeUpTo (PolynomiallyBounded.const 1) hwithin
      fun _ _ => by
        simpa only [inv_pow] using negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)
  let D : ℕ → List Bool → ProbComp Bool := fun _ w => pure (w.headD false)
  have hD_ppt : IsPPT encBool D := by
    have hdet : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
        (encProd encUnary encBits) encBool := by
      have hfn : (fun p : ℕ × List Bool => p.2.headD false) =
          fun p => p.2.head?.getD false := by
        funext p; cases p.2 <;> rfl
      rw [hfn]
      ppt
    exact hdet.isPPTOn.isPPT
  obtain ⟨budget, hpoly, hctrl⟩ :=
    Game.exists_polyControlSchedule_of_isPPT hD_ppt (PolynomiallyBounded.const 1)
  refine ⟨hwithin, hasym, D, ⟨budget, hpoly, hctrl⟩, fun n => ?_⟩
  have hnull : nullBitSampleGame D n = PMF.pure false := by
    simp [nullBitSampleGame, D]
  have hrare_true : rareBitSampleGame D n true = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    have hrare : rareBitSampleGame D n =
        (PMF.uniformOfFintype (Fin n → Bool)).map fun coins => decide (coins = fun _ => true) := by
      simp [rareBitSampleGame, D, PMF.map, Function.comp_def]
    rw [hrare, PMF.map_apply]
    simp [PMF.uniformOfFintype_apply]
  rw [hnull, Game.advantage_pure_false, Game.succProbability, hrare_true]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]

/-- Real PRG experiment feeding `List.ofFn (G n s)` for uniform `s : Fin n → Bool`. -/
private noncomputable def lengthDoublingPRGRealGame
    (G : ∀ n, (Fin n → Bool) → (Fin (2 * n) → Bool))
    (adversary : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin n → Bool)).bind fun s =>
    ProbComp.eval (adversary n (List.ofFn (G n s)))

/-- Ideal PRG experiment feeding a uniform `2 * n`-bit string `List.ofFn y`. -/
private noncomputable def lengthDoublingPRGIdealGame
    (adversary : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (2 * n) → Bool)).bind fun y =>
    ProbComp.eval (adversary n (List.ofFn y))

/-- Negative witness (#5285): `WithinUnboundedControlTimeUpTo` admits a 0-work-tape finite-state
trie (`almostConstTM`) that hardwires the image of ANY length-doubling generator `G` at `n₀`
(even a secure PRG) in `4 * n₀ + 6` steps, refuting every concrete bound `ε` with
`ε n₀ (4 * n₀ + 6) < 1 - 2 ^ (-n₀)`. -/
theorem not_withinUnboundedControlTimeUpTo_lengthDoublingPRG
    (G : ∀ n, (Fin n → Bool) → (Fin (2 * n) → Bool)) (n₀ : ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hε : ε n₀ (4 * n₀ + 6) < 1 - ((2 : ℝ≥0) ^ n₀)⁻¹) :
    ¬ Game.IndistinguishableWithin (lengthDoublingPRGRealGame G) lengthDoublingPRGIdealGame
        (Game.WithinUnboundedControlTimeUpTo encBool (fun n => 2 * n)) ε := by
  classical
  let T : Finset (List Bool) :=
    Finset.univ.image fun s : Fin n₀ → Bool => List.ofFn (G n₀ s)
  let S : Finset (ℕ × List Bool) := T.image (Prod.mk n₀)
  let f : ℕ × List Bool → Bool := fun p => decide (p ∈ S)
  let A : ℕ → List Bool → ProbComp Bool := fun n y => pure (f (n, y))
  have hcomp : ComputesInTime encBool
      (fun _ _ => almostConstTime (encProd encUnary encBits) encBool f S (encBool false)) A :=
    (computableInTimeAndSpace_almostConstTime (encIn := encProd encUnary encBits)
      (encOut := encBool) f S (encBool false) fun a ha => by simp [f, ha]).computesInTimeOn
  have htime : almostConstTime (encProd encUnary encBits) encBool f S (encBool false) ≤
      4 * n₀ + 6 := by
    unfold almostConstTime
    have hsup : (S.sup fun a => (encProd encUnary encBits a).length + (encBool (f a)).length) ≤
        4 * n₀ + 3 := by
      refine Finset.sup_le fun a ha => ?_
      rcases Finset.mem_image.mp ha with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨s, _, rfl⟩
      simp only [length_encProd, encUnary_apply, encBits_apply, encBool_apply,
        List.length_replicate, List.length_singleton, List.length_ofFn]
      omega
    have hout : (encBool false).length = 1 := by simp [encBool_apply]
    omega
  have hw : Game.WithinUnboundedControlTimeUpTo encBool (fun n => 2 * n) n₀ (4 * n₀ + 6) A :=
    ⟨fun _ _ => almostConstTime (encProd encUnary encBits) encBool f S (encBool false),
      fun _ _ => htime, hcomp⟩
  have hreal : lengthDoublingPRGRealGame G A n₀ = PMF.pure true := by
    have hmem : ∀ s : Fin n₀ → Bool, (n₀, List.ofFn (G n₀ s)) ∈ S := fun s =>
      Finset.mem_image.mpr ⟨List.ofFn (G n₀ s), Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩,
        rfl⟩
    simp [lengthDoublingPRGRealGame, A, f, hmem]
  have hideal : lengthDoublingPRGIdealGame A n₀ true ≤ ((((2 : ℝ≥0) ^ n₀)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    have heval : lengthDoublingPRGIdealGame A n₀ =
        (BitString.uniformList (2 * n₀)).map fun y => decide (y ∈ T) := by
      simp only [lengthDoublingPRGIdealGame, BitString.uniformList, A, f, PMF.map,
        PMF.bind_bind, ProbComp.eval_pure]
      refine congrArg _ (funext fun y => ?_)
      simp [S]
    rw [heval, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have hpre : (fun y => decide (y ∈ T)) ⁻¹' {true} = (T : Set (List Bool)) := by
      ext y
      simp
    rw [hpre]
    have hT_card : T.card ≤ 2 ^ n₀ :=
      Finset.card_image_le.trans (by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
    refine (BitString.toOuterMeasure_uniformList_finset_le (2 * n₀) T).trans ?_
    calc
      (T.card : ℝ≥0∞) * (1 / 2 ^ (2 * n₀))
        ≤ ((2 ^ n₀ : ℕ) : ℝ≥0∞) * (1 / 2 ^ (2 * n₀)) := by gcongr
      _ = ((((2 : ℝ≥0) ^ n₀)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
          rw [one_div, two_mul, pow_add, ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
            (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), ← mul_assoc, Nat.cast_pow,
            Nat.cast_ofNat, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
            (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul,
            ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat]
  exact Game.IndistinguishableWithin.not_of_pure_true_and_ideal_le hreal hideal hw hε

end Cslib.Tests.ConcreteSecurity

end ConcreteSecuritySection
