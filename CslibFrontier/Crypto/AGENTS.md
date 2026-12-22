# Crypto Subtree Guide

Local rules for `CslibFrontier/Crypto/`. Read [AGENTS.md](../../AGENTS.md),
[statements.md](../../policy/statements.md), [taste.md](../../policy/taste.md),
[probabilistic-workflows.md](../../manual/workflows/probabilistic-workflows.md), and
[choosing-models.md](../../manual/workflows/choosing-models.md).

## Single-Def Rule & Core Spine

**Single-Def Rule:** Every core primitive has ONE canonical game spine below. Spec/protocol
modules MUST import and instantiate it (`OracleCodec`/`WordInterface`)—never define a parallel
game, local experiment, or custom `Advantage`.

- **Games & two-stage:** `Game.lean` (`Game.advantage`, `Game.Indistinguishable`),
  `Game/CloseTo.lean`, `Negligible.lean`, `Languages/Probabilistic/Notation.lean` (`Pr[e]`,
  `$ᵗ α`), `Computational/TwoStage.lean` (`TwoStage`, `MessagePair`, `lrExperiment`). Advantages
  in `ℝ≥0`, probs in `ℝ`, exact hops via `ProbComp.eval`, `ℝ≥0∞` private.
- **UC:** `Protocols/UC/{Execution,Emulation,Computational,WordInterface,Norm}.lean` (`Witness`,
  `EmulatesOn`, `WordInterface`, `uc_norm`).
- **Encodings & tactics:** `structure` + `enc_structure`/`dec_structure` (no `.1.2`),
  `OracleCodec`, `pmf_norm`, `runWith_norm`, `pmf_swap`/`pmf_hoist`, `peel_binds`/`game_trans`,
  `supp_cases`, `ppt`/`realize_ppt`, `negligible`, `do` notation.

## Canonical Primitive Games Index

Paths under `CslibFrontier/Crypto/` unless prefixed `Languages/`.

| Primitive | Canonical module | Canonical declarations |
|---|---|---|
| `NonceAEAD` | `Computational/Encryption/NonceBased{,/Basic}.lean` | `NonceCipher`, `INDCPA`, `INDCPAAD`, `INTCTXT`, `CiphertextIntegrity`, `AEAD`, `AE`, `MRAE`, `CMT1`, `CMT4` |
| `KEM` | `Computational/Encryption/{KEM,Hybrid,Hybrid/CCA}.lean` | `KEM`, `cpaExperiment`, `KEMINDCPA`, `kemCCARealGame`/`kemCCAIdealGame` |
| `PKE` | `Computational/Encryption/{Scheme,Basic,PublicKeyCPA,CCA}.lean` | `PKE`, `cpaExperiment`, `INDCPAOn`/`WordINDCPA`, `WordINDCPAOracle`, `INDCCA2On`/`WordINDCCA2` |
| `Signature` | `Computational/{Signature,WordSignature,Signature/{Scheme,VerificationQueries}}.lean` | `Signature.Scheme`, `SignatureScheme.EUFCMA`, `WordSignatureScheme.{EUFCMA,SUFCMA}` |
| `MAC` | `Computational/MAC.lean` | `MACScheme.{EUFCMA,SUFCMA}`, `NonceMACScheme.{SUFCMA,EUFCMA}` |
| `PRF` | `Computational/PseudorandomFunction.lean` | `prfRealGame`, `prfIdealGame`, `PseudorandomFunctionOver`, `PseudorandomFunction` |
| `PRP` | `Computational/PseudorandomPermutation.lean` | `BlockCipher`, `PRP`, `StrongPRP` |
| `PRG` | `Computational/PseudorandomGenerator.lean` (`Primitives/PRG/Game.lean`) | `PseudorandomGenerator`, `PRG.wordFamily`, `PRG.Family.Secure` |
| `CRHF` | `Computational/CollisionResistant.lean` | `CollisionResistantForOn`, `CollisionResistantOn`, `CollisionResistant`, `HashFamily` |
| `KDF` | `Computational/KeyDerivation.lean` | `KeyDerivation.{realGame,idealGame,Secure}` |
| `RO` | `Languages/Probabilistic/RandomOracle.lean`; `Protocols/UC/Functionality/RandomOracle.lean` | `RandomOracle.answer`, `memoize`; `UC.fro`, `UC.froDyadic` |
| `G_RO` | `Protocols/UC/{GlobalSetup,Constructions/UCGlobalSetup/GlobalRO}.lean` | `UC.gRO`, `UC.GlobalSetup`, `GlobalExec`, `GRealizes` |

## Spec-Author Quick Map

1. **AEAD/SIV/chunked/nonce-ext:** `NonceCipher` (`NonceBased/Basic.lean` zero-TM; spine `NonceBased.lean`) → `AE`/`MRAE`/`CMT1`/`CMT4`/`AEAD`.
2. **KEM/HPKE/PQ hybrid:** `KEM` + `KEMINDCPA`/`kemCCARealGame` + `KeyDerivation.Secure`.
3. **Sig/MAC/hash:** `WordSignatureScheme` / `MACScheme` / `NonceMACScheme` / `CollisionResistantOn`.
4. **ROM/UC:** `RandomOracle.answer` or `UC.fro` (local) / `UC.gRO`, `UC.GlobalSetup` (global).

## Security & Hygiene

- Explicit reductions/simulators with `IsPPTOn`/`IsOraclePPTOn` certificates; asymptotic first;
  register in [assumptions.md](../../manual/programs-crypto-and-probability/assumptions.md) and run
  `check_hardness_assumptions.py` + `check_security_premises.py`.
- Minimal `public import`s, no `import all`; edit registries only (never frozen manual chapters).
