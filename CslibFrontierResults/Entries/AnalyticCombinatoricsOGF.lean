/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Analytic.OGF

/-!
# Collected results: unlabelled combinatorial classes and ordinary generating functions
-/

register_result "flajolet-sedgewick-unlabelled-ogf-admissibility" where
  title := "Basic OGF admissibility for unlabelled constructions (sum, product, sequence, and \
    Euler-product multiset/powerset; excluding CYC and Pólya exp–log forms)"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Theorem I.1 (Basic admissibility, unlabelled universe: sum, product, sequence, \
        and Euler-product multiset/powerset clauses; excluding CYC and Pólya exp–log forms)",
      locator := "Chapter I, §I.2.2, Theorem I.1, printed pp. 27–30 \
        (Eqs. (22) and (25), pp. 28–29)" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.CombClass.ogf_sum,
    Cslib.Combinatorics.Analytic.CombClass.ogf_prod,
    Cslib.Combinatorics.Analytic.CombClass.ogf_seq_mul,
    Cslib.Combinatorics.Analytic.CombClass.ogf_seq_inv,
    Cslib.Combinatorics.Analytic.CombClass.hasProd_ogf_mset,
    Cslib.Combinatorics.Analytic.CombClass.hasProd_ogf_pset,
    Cslib.Combinatorics.Analytic.CombClass.hasProd_ogf_pset_of_count_zero
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.CombClass.ogf_epsilon,
    Cslib.Combinatorics.Analytic.CombClass.ogf_atom,
    Cslib.Combinatorics.Analytic.CombClass.ogf_pow,
    Cslib.Combinatorics.Analytic.CombClass.ogf_seqPos_mul,
    Cslib.Combinatorics.Analytic.CombClass.coeff_prod_mset_inv_eq,
    Cslib.Combinatorics.Analytic.CombClass.coeff_prod_pset_eq
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check (not human review) by \
    codex-source-18165 at aa5ebb80718e of statements and locators against the authors' public \
    PDF (https://ac.cs.princeton.edu/home/AC.pdf, SHA-256 \
    0ea919997c052b567fad61407092f79d6ce9dd17934c7e9f124dcde3390d5584; physical printing not \
    consulted): \
    https://github.com/cslib-community/cslib-frontier/pull/18165#issuecomment-7865766949."
  scope := "Unlabelled combinatorial classes CombClass (§I.1, Definitions I.1–I.4, pp. 16, 19) \
    and five of the six constructions of Theorem I.1 (p. 27): disjoint union (+), Cartesian \
    product (×), sequence (SEQ), multiset (MSET, Euler-product form Eq. (25) over any field in \
    the coefficientwise PowerSeries.WithPiTopology), and powerset (PSET, Euler-product form \
    Eq. (22) over any commutative semiring). The explicit guard h0 : A.count 0 = 0 on seq, \
    seqPos, and mset corresponds directly to the source's well-definedness and admissibility \
    condition B_0 = ∅ (pp. 25, 27, 29; Appendix A.5, p. 731), ensuring finite size fibers and \
    formal convergence of (1 - A(X))⁻¹. For pset, finite subsets of the finite fiber A_0 remain \
    finite and multiply every count by 2 ^ A.count 0, so pset and hasProd_ogf_pset omit B_0 = ∅ \
    and keep the k = 0 factor, while hasProd_ogf_pset_of_count_zero adds A.count 0 = 0 to match \
    Theorem I.1's k ≥ 1 indexing. The cycle construction (CYC) and the Pólya exp–log forms \
    exp(∑_{k ≥ 1} B(z^k)/k) and exp(∑_{k ≥ 1} (-1)^{k-1} B(z^k)/k) of Theorem I.1 are not \
    formalized in this entry and remain open under #18163."

register_result "flajolet-sedgewick-ogf-pointing-and-substitution" where
  title := "OGF admissibility of pointing and combinatorial substitution"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Theorem I.4 (Pointing and substitution)",
      locator := "Chapter I, §I.6.2, Definition I.14 and Theorem I.4, printed pp. 86–87; \
        Appendix A.5, printed p. 731" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.CombClass.ogf_point,
    Cslib.Combinatorics.Analytic.CombClass.ogf_subst
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check (not human review) by \
    codex-source-18165 at aa5ebb80718e of statements and locators against the authors' public \
    PDF (https://ac.cs.princeton.edu/home/AC.pdf, SHA-256 \
    0ea919997c052b567fad61407092f79d6ce9dd17934c7e9f124dcde3390d5584; physical printing not \
    consulted): \
    https://github.com/cslib-community/cslib-frontier/pull/18165#issuecomment-7865766949."
  scope := "Pointing Θ A (Fin n × A.carrier n) and substitution A ∘ B \
    (Σ k, A.carrier k × (B.pow k).carrier n) of unlabelled combinatorial classes (Definition I.14, \
    pp. 86–87): pointing translates to X * PowerSeries.derivative (A.ogf R) over any commutative \
    semiring R, and substitution translates to PowerSeries.subst (B.ogf R) (A.ogf R) over any \
    commutative ring R. The explicit guard h0 : B.count 0 = 0 on subst enforces the source's \
    size-zero exclusion C_0 = ∅ ([z^0] C(z) = 0, Appendix A.5, p. 731), which is required for \
    finite size fibers of A ∘ B (bounding contributing outer sizes by k ≤ n when A is infinite) \
    and for formal power series composition (PowerSeries.HasSubst)."

register_result "flajolet-sedgewick-ogf-classical-families" where
  title := "Symbolic OGF enumeration of binary words, integer compositions, plane binary trees, \
    and integer partitions"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Example I.1, §I.2.3 (Binary words), §I.3.1 Eqs. (36), (37), and (39) \
        (with Eq. (38) specification only), §I.3.2 Eq. (49), and Example I.13 (Binary trees: \
        internal-node specification, quadratic OGF equation, and Catalan counts)",
      locator := "Chapter I, printed pp. 16, 31, 34, 39–41, 47–48, 65, 67" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.CombClass.ogf_binaryWords_mul,
    Cslib.Combinatorics.Analytic.CombClass.count_binaryWords,
    Cslib.Combinatorics.Analytic.CombClass.ogf_compositions_mul,
    Cslib.Combinatorics.Analytic.CombClass.count_compositions_succ,
    Cslib.Combinatorics.Analytic.CombClass.ogf_binaryTrees_eq,
    Cslib.Combinatorics.Analytic.CombClass.count_binaryTrees,
    Cslib.Combinatorics.Analytic.CombClass.hasProd_ogf_intPartitions,
    Cslib.Combinatorics.Analytic.CombClass.count_intPartitions,
    Cslib.Combinatorics.Analytic.CombClass.hasProd_ogf_distinctPartitions,
    Cslib.Combinatorics.Analytic.CombClass.count_distinctPartitions
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.CombClass.count_compositions_eq_card,
    Cslib.Combinatorics.Analytic.CombClass.ogf_binaryTrees_eq_catalanSeries
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check (not human review) by \
    codex-source-18165 at aa5ebb80718e of statements and locators against the authors' public \
    PDF (https://ac.cs.princeton.edu/home/AC.pdf, SHA-256 \
    0ea919997c052b567fad61407092f79d6ce9dd17934c7e9f124dcde3390d5584; physical printing not \
    consulted): \
    https://github.com/cslib-community/cslib-frontier/pull/18165#issuecomment-7865766949."
  scope := "Applies the symbolic OGF transfer theorems to five classical Chapter I families and \
    identifies their counting sequences with Mathlib's canonical types: binary words \
    SEQ(Z + Z) (2^n, pp. 16, 31, 34), integer compositions SEQ(SEQ₊(Z)) (2^(n-1) for n ≥ 1 and \
    Composition n, §I.3.1 Eqs. (36)–(37), pp. 40–41), plane binary trees T ≃ ε + Z × (T × T) \
    (T(X) = 1 + X * T(X)^2, BinaryTree Unit, catalan n, and PowerSeries.catalanSeries, \
    Figure I.13 and Example I.13, pp. 65, 67), integer partitions MSET(SEQ₊(Z)) (specification \
    Eq. (38), Euler product §I.3.1 Eq. (39), and Nat.Partition n, p. 41), and partitions into \
    distinct parts PSET(SEQ₊(Z)) (Euler product §I.3.2 Eq. (49) and Nat.Partition.distincts n, \
    p. 48). The Pólya exponential OGF identity P(z) = exp(∑_{k ≥ 1} I(z^k)/k) on the RHS of \
    Eq. (38), the closed-form radical (1 - √(1 - 4z))/(2z) and all-nodes/pruned variants of \
    Example I.13, restricted-summand Proposition I.1 (arbitrary T ⊆ Z_{≥1}, p. 42), cyclic \
    compositions (wheels), general simple varieties of trees (Proposition I.5), and asymptotic \
    formulas are not part of this entry and remain open under #18163."
