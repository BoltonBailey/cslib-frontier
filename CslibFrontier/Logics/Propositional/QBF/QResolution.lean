/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.QBF.QResolution.Defs
public import CslibFrontier.Logics.Propositional.QBF.QResolution.Soundness
public import CslibFrontier.Logics.Propositional.QBF.QResolution.Strategy
public import CslibFrontier.Logics.Propositional.QBF.QResolution.XORBounds
public import CslibFrontier.Logics.Propositional.QBF.QResolution.KBKF
public import CslibFrontier.Logics.Propositional.QBF.QResolution.KBKFLowerBound

/-!
# Q-Resolution, QU-Resolution, Strategy Extraction, and Exponential QBF Lower Bounds

Re-exports the six focused submodules formalizing proof complexity for quantified Boolean formulas
in prenex conjunctive normal form (`PCNF`) atop canonical `Cslib.Logic.PL.QBF` and
`Cslib.Logic.PL.CNF`:

* `QResolution.Defs`: prenex CNF formulas (`PCNF`), quantifier prefix metadata, and **Q-Resolution**
  (`PCNF.IsProof false`, [KleineBuningKarpinskiFlogel1995]) / **QU-Resolution**
  (`PCNF.IsProof true`, [VanGelder2012]) derivations and core invariants.
* `QResolution.Soundness`: causal universal strategies (`PCNF.evalPrefStrategy`), soundness of
  `QU-Resolution` (`PCNF.IsProof.soundness`, `PCNF.IsProof.exists_winningStrategy`), and refutation
  completeness of `Q-Resolution` (`PCNF.completeness_qRes`, `PCNF.refutable_iff_eval_false`).
* `QResolution.Strategy`: `ClauseDecisionList` strategy extraction
  (`strategyExtraction_quRes_clauseDL`, [BeyersdorffChewJanota2019]) and compilation to canonical
  separable-comparison decision lists (`exists_isDecisionList_separable_of_clauseDL`).
* `QResolution.XORBounds`: unconditional `2 ^ Ω(n)` `QU-Resolution` lower bounds on `QParity_n`
  (`qParity_quRes_lowerBound`) and `QDotProduct_n` (`qDotProduct_quRes_lowerBound`).
* `QResolution.KBKF`: the `KBKF_n` formula family (`kbkfPCNF`, `kbkfPCNF_wellFormed`,
  `kbkfPCNF_eval_false`) and `O(n)`-size `QU-Resolution` refutations (`kbkf_quRes_upperBound`).
* `QResolution.KBKFLowerBound`: exponential `2 ^ (n - 1)` `Q-Resolution` lower bound on `KBKF_n`
  (`kbkf_qRes_lowerBound`) and strict separation `Q-Res ⊊ QU-Res` (`qRes_lt_quRes_kbkf`).

## References

* [H. Kleine Büning, M. Karpinski, A. Flögel, *Resolution for Quantified Boolean Formulas*]
  [KleineBuningKarpinskiFlogel1995]
* [A. Van Gelder, *Contributions to the Theory of Practical Quantified Boolean Formula Solving*]
  [VanGelder2012]
* [O. Beyersdorff, L. Chew, M. Janota, *New Resolution-Based QBF Calculi and Their Proof
  Complexity*][BeyersdorffChewJanota2019]
-/
