/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification.UnrestrictedMembership
public import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification.Membership
public import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification.Inverse
import CslibFrontier.Computability.Complexity.Problems.Unification.Hardness

/-!
# P-completeness of unification on term DAGs and unrestricted unification on strings

Two vertices of one shared table denote finite first-order terms. Can a single
substitution make those terms equal? Both finite and possibly infinite images
give P-complete problems. We prove the decision parts of
Theorems 1 and 2 of [DworkKanellakisMitchell1984] under deterministic logspace
many-one reductions. The same translation gives the unrestricted decision
result on strings (pp. 35–36). The bounds are in bits on multitape machines.

## Reading alongside Dwork, Kanellakis and Mitchell

* §2.1, pp. 37–38. `TermGraphQuery` uses the same words as one-sided matching.
  `toDAG` translates two explicit prefix terms over the fixed signature into one
  simple DAG. `fromDAG` recovers the original bits and also works on other
  simple DAGs whose two terms use that signature.
  The two terms may share variable leaves. The selected vertices
  may coincide or have incoming edges.
* §§2.2–3, pp. 39–42. DKM cite polynomial bounds for finite
  unification on p. 40 and for both variants on p. 42.
  Our reduction `equations` assigns a fresh variable to each vertex and
  constrains its value by one row. We apply the explicit finite solver to
  the packed equations without expanding shared subterms. For unrestricted
  unification we compute the least correspondence equivalence on the table
  itself and only check for clashes.
* §§3–4, pp. 42–46. The circuit equations in `Unification.mcvToUnification_mem_iff`
  have a finite solution for a false output and no solution even in infinite
  trees for a true output (Theorem 2, p. 45). Translating explicit terms to
  simple DAGs transfers hardness to both DAG languages. Composing this same
  translation with the simple DAG decision procedure gives a polynomial-time
  test for unrestricted unification on explicit terms.

## Main results

* `unifiable_logSpaceComplete` allows arbitrary sharing.
* `simpleUnifiable_logSpaceComplete` allows only leaves to be shared.
* `Cslib.Complexity.TermGraphUnification.unrestrictedUnifiable_logSpaceComplete` and
  `simpleUnrestrictedUnifiable_logSpaceComplete` give the same DAG bounds when
  a substitution can introduce infinite trees.
* `Cslib.Complexity.Unification.unrestrictedUnifiable_logSpaceComplete` gives the
  unrestricted bound for two explicit terms over the fixed signature.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], §§1–4.
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Complexity

namespace TermGraphUnification

open TermGraphQuery

/-- The word written by `toDAG` preserves finite unifiability in both DAG languages. -/
theorem enc_toDAG_mem_iff (onlySimple : Bool) (p : UnificationInstance Unification.language ℕ) :
    encInstance (toDAG p) ∈ (if onlySimple then simpleUnifiable else unifiable) ↔
      p ∈ Unifiable Unification.language ℕ := by
  obtain ⟨b, s, H, l, r⟩ := toDAG_spec p
  cases onlySimple <;>
    simp only [Bool.false_eq_true, ↓reduceIte, unifiable, simpleUnifiable,
      encInstance.injective.mem_set_image] <;> simp [b, s, H, l, r, unifiable_embed_iff]

-- One translation proves hardness for both languages.
private theorem logSpaceHard (onlySimple : Bool) :
    LogSpaceHard @P encBits (if onlySimple then simpleUnifiable else unifiable) :=
  Unification.logSpaceHard.trans
    ⟨_, toDAG_logSpace.encoding_comp, fun p => (enc_toDAG_mem_iff onlySimple p).symm⟩

/-- Finite unifiability on general term DAGs is P-complete. -/
theorem unifiable_logSpaceComplete : LogSpaceComplete @P encBits unifiable :=
  ⟨unifiable_mem_P, logSpaceHard false⟩

/-- Finite unifiability stays P-complete when only leaves can be shared. -/
theorem simpleUnifiable_logSpaceComplete : LogSpaceComplete @P encBits simpleUnifiable :=
  ⟨simpleUnifiable_mem_P, logSpaceHard true⟩

/-! ### Possibly infinite solutions -/

/-- The word written by `toDAG` preserves unrestricted unifiability in both DAG languages,
even though a solution in the graph language may use additional function symbols. -/
theorem enc_toDAG_mem_unrestricted_iff (onlySimple : Bool)
    (p : UnificationInstance Unification.language ℕ) :
    encInstance (toDAG p) ∈
      (if onlySimple then simpleUnrestrictedUnifiable else unrestrictedUnifiable) ↔
        p ∈ UnrestrictedUnifiable Unification.language ℕ := by
  obtain ⟨b, s, H, l, r⟩ := toDAG_spec p
  cases onlySimple <;>
    simp only [Bool.false_eq_true, ↓reduceIte, unrestrictedUnifiable,
      simpleUnrestrictedUnifiable, encInstance.injective.mem_set_image] <;>
    simp [b, s, H, l, r, unrestrictedUnifiable_embed_iff]

private theorem unrestrictedReducible (onlySimple : Bool) :
    LogSpaceReducible (encUnificationInstance Unification.language ℕ Unification.symbolCode)
      encBits (UnrestrictedUnifiable Unification.language ℕ)
      (if onlySimple then simpleUnrestrictedUnifiable else unrestrictedUnifiable) :=
  ⟨_, toDAG_logSpace.encoding_comp, fun p => (enc_toDAG_mem_unrestricted_iff onlySimple p).symm⟩

end TermGraphUnification

namespace Unification

private theorem unrestrictedUnifiable_logSpaceHard :
    LogSpaceHard @P (encUnificationInstance language ℕ symbolCode)
      (UnrestrictedUnifiable language ℕ) :=
  logSpaceHard_of_subset unifiable_subset_unrestrictedUnifiable (Set.Subset.refl _)

/-- Deciding whether a substitution by possibly infinite trees identifies two explicit
finite terms is P-complete under deterministic logspace many-one reductions. The prefix
encoding uses one binary constructor, two constants and binary variable numbers.
This is the unrestricted string decision result of [DworkKanellakisMitchell1984],
pp. 35–36, via the translation on p. 38 and Theorem 2 on p. 45. -/
theorem unrestrictedUnifiable_logSpaceComplete :
    LogSpaceComplete @P (encUnificationInstance language ℕ symbolCode)
      (UnrestrictedUnifiable language ℕ) :=
  ⟨(TermGraphUnification.unrestrictedReducible true).polyTimeReducible.mem_P
    TermGraphUnification.simpleUnrestrictedUnifiable_mem_P,
    unrestrictedUnifiable_logSpaceHard⟩

end Unification

namespace TermGraphUnification

/-- Unrestricted unifiability on general term DAGs is P-complete
([DworkKanellakisMitchell1984], Theorem 1, decision part). -/
theorem unrestrictedUnifiable_logSpaceComplete :
    LogSpaceComplete @P encBits unrestrictedUnifiable :=
  ⟨unrestrictedUnifiable_mem_P,
    Unification.unrestrictedUnifiable_logSpaceHard.trans (unrestrictedReducible false)⟩

/-- Unrestricted unifiability stays P-complete with sharing confined to leaves
([DworkKanellakisMitchell1984], Theorem 2, decision part). -/
theorem simpleUnrestrictedUnifiable_logSpaceComplete :
    LogSpaceComplete @P encBits simpleUnrestrictedUnifiable :=
  ⟨simpleUnrestrictedUnifiable_mem_P,
    Unification.unrestrictedUnifiable_logSpaceHard.trans (unrestrictedReducible true)⟩

end TermGraphUnification

end Cslib.Complexity
