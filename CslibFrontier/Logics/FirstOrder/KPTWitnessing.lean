/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Basic
public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Theorem
public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Protocol
public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Hierarchy
public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Conditional

/-!
# Krajíček–Pudlák–Takeuti (1991) KPT Witnessing and Universal Herbrand Theorem

This umbrella module re-exports the five focused submodules formalizing the
Krajíček–Pudlák–Takeuti (1991, Lemma 2; *Ann. Pure Appl. Logic* 52(1–2):143–153)
Student–Teacher Witnessing Theorem, Herbrand's Theorem for arbitrary universal first-order
theories, interactive Student–Teacher protocol semantics, sharp round-count and Herbrand-width
hierarchy separations, abstract conditional single-term witnessing, and the concrete finite
9-symbol, 16-axiom quantifier-free universal conditional-arithmetic base theory:

- `KPTWitnessing.Basic`: multi-variable and single-variable KPT/Herbrand disjunction definitions
  (`mvKptSubst`, `mvKptDisjunction`, `mvHerbrandDisjunction`, `kptSubst`, `kptDisjunction`,
  `herbrandDisjunction`), syntactic preservation (`isUniversal_closeAll`, `isQF_subst`), and
  realization characterizations.
- `KPTWitnessing.Theorem`: cumulative-stage compactness proof of the bidirectional KPT Witnessing
  Theorems (`kpt_multivar_semantic_iff`, `kpt_multivar_iff`, `kpt_fin_iff`,
  `kpt_closed_exists_forall_iff`, `kpt_witnessing_iff`) and Universal Herbrand Theorems
  (`herbrand_multivar_iff`, `herbrand_fin_iff`, `herbrand_universal_exists`,
  `herbrand_closeEx_iff`, `herbrand_guarded_universal_exists`).
- `KPTWitnessing.Protocol`: interactive `k`-round Student–Teacher strategies
  (`StudentTeacherStrategy`, `TeacherStrategy`, `SimpleTeacherStrategy`, `PlayTranscript`,
  `playPrefix`, `playTranscript`), adaptive and honest-teacher equivalences, and structural
  invariance (`pad`, `onLHom`, embeddings, isomorphisms, `append`).
- `KPTWitnessing.Hierarchy`: sharp unary-chain (`chainLang`, `kpt_round_hierarchy_strict`,
  `kpt_one_vs_two_separation`), fixed-signature (`orderLang`, `kpt_strict_round_hierarchy`), and
  arbitrary-width Herbrand (`finConstLang`, `herbrand_finConst_width_separation`) separations.
- `KPTWitnessing.Conditional`: abstract conditional case-splitting (`HasCaseSplit`,
  `HasBooleanCondBasis`, `herbrand_multivar_single_term_iff`, `herbrand_single_term_iff`) and the
  finite 9-symbol, 16-axiom universal conditional-arithmetic fragment (`condArithLang`,
  `condArithTheory`, `natCondArithStructure`, `condArith_multivar_single_term_witnessing_iff`,
  `condArith_single_term_witnessing_iff` — not Cook's `PV` or KPT's `PV₁`).
-/
