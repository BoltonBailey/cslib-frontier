/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwoHierarchy.BeigelOmb
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwoHierarchy.Collapse
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwoHierarchy.DlEq
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwoHierarchy.PatternMatrix

/-!
# Complete Depth-2 Threshold Weight Hierarchy and `PP^{cc} ⊂ UPP^{cc}`

Re-exports the depth-two threshold weight hierarchy and the exponential separation
`PP^{cc} ⊂ UPP^{cc}` across four focused submodules:

1. `DepthTwoHierarchy.Collapse`: `MajDepth 2 = MajOfMajClass`, `OrOfEmajClass ⊆ MajOfMajClass`,
   and `MajOfEthrClass = MajOfMajClass` [GoldmannHastadRazborov1992], [Hofmeister1996],
   [HansenPodolskii2010].
2. `DepthTwoHierarchy.BeigelOmb`: `omb`, noisy quadratic-node Lagrange jump lemma, and Beigel's
   PTF dynamic-range, integer-weight, and approximate-degree bounds [Beigel1994].
3. `DepthTwoHierarchy.PatternMatrix`: pattern-matrix `MAJ ∘ GT`/`MAJ ∘ THR_∞` and `PP^{cc}` lower
   bounds on `OMB ∘ PM` and `tribes ∘ PM`, `MajOfThrClass ⊂ ThrOfPolyThrClass`, and `PPCC ⊂ UPPCC`
   [BabaiFranklSimon1986], [BuhrmanVereshchaginDeWolf2007], [Sherstov2007],
   [Sherstov2011PatternMatrix].
4. `DepthTwoHierarchy.DlEq`: `DL-EQ` `2^{Ω(n^{1/4})}` sign-rank bound, depth-2 `THR_∞ ∘ THR_∞`
   upper bound, and `ThrOfPolyThrClass ⊂ ConstDepthAt WeightedThreshold.interpretation 2`
   [ChattopadhyayMande2018].

## References

* [Babai, Frankl, Simon][BabaiFranklSimon1986]; [Beigel][Beigel1994];
  [Buhrman, Vereshchagin, de Wolf][BuhrmanVereshchaginDeWolf2007];
  [Chattopadhyay, Mande][ChattopadhyayMande2018];
  [Goldmann, Håstad, Razborov][GoldmannHastadRazborov1992];
  [Hansen, Podolskii][HansenPodolskii2010]; [Hofmeister][Hofmeister1996];
  [Sherstov][Sherstov2007], [Sherstov][Sherstov2011PatternMatrix].
-/
