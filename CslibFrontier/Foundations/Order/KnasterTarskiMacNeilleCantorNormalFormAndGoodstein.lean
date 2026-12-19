/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.BanachCBS
public import CslibFrontier.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.MacNeille
public import CslibFrontier.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.CNF
public import CslibFrontier.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.CantorNormalForm
public import CslibFrontier.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.Goodstein

/-!
# Banach–CBS, MacNeille Completion, Cantor Normal Form, and Goodstein Termination

Umbrella barrel re-exporting the five focused public submodules under
`CslibFrontier/Foundations/Order/KnasterTarskiMacNeilleCantorNormalFormAndGoodstein/`
(strictly zero-`Real`, zero-`Complex`, and `0` `noncomputable` public declarations):

* `KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.BanachCBS`: S. Banach's (1924) monotone
  complement-image `OrderHom.lfp` decomposition, the Cantor–Bernstein–Schröder bijection theorem,
  and the computable finite equivalence `cantorBernsteinFinEquiv`.
* `KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.MacNeille`: H. M. MacNeille's (1937)
  normal-cut `CompleteLattice`, join- and meet-dense principal embedding, and universal `OrderIso`
  characterization.
* `KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.CNF`: computable syntactic Cantor normal
  form trees `CNFOrd`, `cnfLt`, `IsCantorNormal`, `NormalCNF`, ordinal arithmetic operations,
  Hessenberg natural sum `cnfNatAdd`, and `CNFOrdLt`.
* `KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.CantorNormalForm`: computable
  `LinearOrder NormalCNF`, ordinal arithmetic and Hessenberg natural sum laws, G. Gentzen's (1936)
  exponential accessibility jump, and well-foundedness below `ε_0`.
* `KnasterTarskiMacNeilleCantorNormalFormAndGoodstein.Goodstein`: R. L. Goodstein's (1944) unique
  hereditary base-`b` representation, ordinal invariance and strict descent under
  base-bump-minus-one, unconditional termination with unique stopping time `∃! K`, and quadratic
  growth on `m = 4`.

## References

* G. Cantor, *Beiträge zur Begründung der transfiniten Mengenlehre (Zweiter Artikel)*,
  *Mathematische Annalen* 49 (1897), 207–246
* E. Schröder, *Ueber zwei Definitionen der Endlichkeit und G. Cantor'sche Sätze*, *Nova Acta
  Academiae Caesareae Leopoldino-Carolinae Germanicae Naturae Curiosorum* 71 (1898), 303–362
* F. Bernstein, in É. Borel, *Leçons sur la théorie des fonctions*, Gauthier-Villars (1898),
  103–107
* G. Hessenberg, *Grundbegriffe der Mengenlehre*, Vandenhoeck & Ruprecht (1906)
* S. Banach, *Un théorème sur les transformations biunivoques*, *Fundamenta Mathematicae* 6
  (1924), 236–239
* B. Knaster, *Un théorème sur les fonctions d'ensembles*, *Annales de la Société Polonaise de
  Mathématiques* 6 (1928), 133–134
* G. Gentzen, *Die Widerspruchsfreiheit der reinen Zahlentheorie*, *Mathematische Annalen* 112
  (1936), 493–565
* H. M. MacNeille, *Partially ordered sets*, *Transactions of the American Mathematical Society*
  42 (1937), 416–460
* R. L. Goodstein, *On the restricted ordinal theorem*, *Journal of Symbolic Logic* 9 (1944),
  33–41
* A. Tarski, *A lattice-theoretical fixpoint theorem and its applications*, *Pacific Journal of
  Mathematics* 5 (1955), 285–309
-/
