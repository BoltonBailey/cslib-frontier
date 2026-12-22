# Universal Composability Instructions (`CslibFrontier/Crypto/Protocols/UC/`)

UC area guide supplementing root [AGENTS.md](../../../../AGENTS.md),
[policy/statements.md](../../../../policy/statements.md#security-theorems),
[manual/workflows/uc-tcb-audit.md](../../../../manual/workflows/uc-tcb-audit.md) (security layers,
TCB glossary, Canetti deviations, and audit checklist), and
[manual/workflows/probabilistic-workflows.md](../../../../manual/workflows/probabilistic-workflows.md#certify-strict-ppt-and-uc-oracle-handlers)
(`realize_ppt`, `PortCodec.lean`, `UC/PPT/Composition.lean` rule selection, and off-invariant state
sanitization). Keep this file under 4 KB (`scripts/check_hygiene.py`).

## Concrete UC and Core-Unification Conventions (#11047, #10823, #2205)

- **Statistical machine replacement and concrete `fsfe` bounds:** Reuse
  [MachineClosenessConcrete.lean](MachineClosenessConcrete.lean) and
  [DistributedConcrete.lean](DistributedConcrete.lean) for concrete statistical machine
  replacement (and [SFEConcrete.lean](SFEConcrete.lean) for concrete `fsfe` honest-input privacy
  and output-distinguishing separation).
- **Concrete reduction beneath asymptotic `EmulatesOn`:** Alongside the asymptotic headline
  required first by [policy/statements.md](../../../../policy/statements.md#security-theorems),
  prefer proving an explicit concrete `(t, q, ε)` reduction lemma underneath and deriving the
  asymptotic statement where supported (#11047).
- **Core compatibility:** Keep new composition-core APIs compatible with additive-first
  ambient-oracle unification (#10823) and machine-model-polymorphic resource budgets (#11047), and
  keep `CostedIR` proof-side only (#2205).

## Construction Layout and Audits

- Split constructions into `Defs` / `Ports` / `Certificates` (or `SimStep` + `SimBounds`) /
  `Realize` (or `Security`) so protocol specifications stay readable apart from wire codecs and PPT
  proofs.
- Name the security layer and any `Profile` restrictions upfront in declarations, docstrings, and
  PR descriptions (pairing restricted testers with a dummy-adversary witness where applicable), and
  verify every headline against
  [uc-tcb-audit.md](../../../../manual/workflows/uc-tcb-audit.md) (`lake exe check_axioms` covers
  standard axioms; add `#print axioms` guards only for strict subsets).
