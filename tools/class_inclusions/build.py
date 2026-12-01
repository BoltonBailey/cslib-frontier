#!/usr/bin/env python3
"""Build the interactive complexity-class zoo for the API documentation site (stdlib only).

    python3 tools/class_inclusions/build.py --index DIR/declarations/declaration-data.bmp

Writes `index.html`, `zoo.js`, and `search-index.json` into `tools/class_inclusions/_site/` (or
`--output`). The API documentation workflow builds the page from the doc-gen4 declaration index of
the same run and publishes it at https://www.cslib.io/cslib-frontier/class-inclusions/, so every
link describes the published library.

Two layers are combined for every ordered pair of classes `A`, `B` in each grid:

* **The library.** Unconditional theorems named `A_subset_B`, `A_ssubset_B`, `A_eq_B` or
  `A_not_subset_B` between classes of a grid are read from the doc-gen4 declaration index, and each
  direct mark links to the theorem's API page. `EXTRA` adds verified instances of parametric
  theorems such as `NC_subset_AC 1` or `SigmaP_subset_PH 2`. Proved inclusions are closed under
  chaining with explicit shortest witness chains, and non-inclusions propagate outward (`Z ⊄ Y`
  with `Z ⊆ A` and `B ⊆ Y` yields `A ⊄ B`) with explicit step-by-step derivations.
* **The literature.** `LITERATURE`, `CO_CLOSED` and `COMPLEMENT` record unconditional inclusions
  and non-inclusions with cited sources, closed to a fixed point under chaining and complements,
  likewise recording explicit witness chains. Pairs neither proved nor refuted are marked open (`?`).

The build fails rather than publishing if any library theorem proves an inclusion or separation that
the literature layer considers open or false, or if any declaration in `EXTRA` is absent from the
index.
"""
from __future__ import annotations

import argparse
from collections import deque
import html
import json
import re
import shutil
import sys
from pathlib import Path
from urllib.parse import quote

HERE = Path(__file__).resolve().parent
LOCAL_PREFIXES = ("./CslibFrontier/", "./Cslib/")
# Top-level namespaces holding unconditional class inclusion theorems (excludes predicate/structure
# dot-notation helpers such as `IsVNPComplete.VNP_subset_VP` or `GridComplete.VP_ssubset_VNP`).
ALLOWED_PARENTS = frozenset({
    "Cslib", "Complexity", "Boolean", "Arithmetic",
})

# Grid label -> token used in Lean theorem names.
UNIFORM: dict[str, str] = {
    "L": "L",
    "SL": "SL",
    "RL": "RL",
    "BPL": "BPL",
    "NL": "NL",
    "P": "P",
    "ZPP": "ZPP",
    "RP": "RP",
    "coRP": "coRP",
    "BPP": "BPP",
    "UP": "UP",
    "NP": "NP",
    "coNP": "coNP",
    "PCP[log,1]": "PCP_log",
    "NIPZK": "NIPZK",
    "NISZK": "NISZK",
    "MA": "MA",
    "AM": "AM",
    "Σ₂ᵖ": "SigmaP_two",
    "Π₂ᵖ": "PiP_two",
    "PH": "PH",
    "⊕P": "ParityP",
    "BQP": "BQP",
    "QMA": "QMA",
    "PP": "PP",
    "PostBQP": "PostBQP",
    "P^PP": "PWithPPOracle",
    "P^#P": "PWithSharpPOracle",
    "PSPACE": "PSPACE",
    "IP": "IP",
    "EXP": "EXP",
    "NEXP": "NEXP",
    "MIP": "MIP",
    "EXPSPACE": "EXPSPACE",
}

CIRCUIT: dict[str, str] = {
    "AC⁰": "AC0",
    "AC⁰[2]": "AC0Mod_two",
    "ACC⁰": "ACC0",
    "TC⁰": "TC0",
    "Formula": "FormulaPoly",
    "NC¹": "NC_one",
    "AC¹": "AC_one",
    "NC²": "NC_two",
    "P/poly": "PPoly",
}

TFNP_GRID: dict[str, str] = {
    "EOPL": "EOPL",
    "SOPL": "SOPL",
    "PLS": "PLS",
    "PPAD": "PPAD",
    "PPADS": "PPADS",
    "PPA": "PPA",
    "PPP": "PPP",
    "TFNP": "TFNP",
}

ALGEBRAIC: dict[str, str] = {
    "VP": "VP",
    "VP̄": "VPBar",
    "VNP": "VNP",
}

# Family metadata for color-coded Hasse diagram nodes and search index subtitles.
CLASS_META: dict[str, tuple[str, str, str]] = {
    # Uniform classes: (family, Lean declaration, concise description)
    "L": ("space", "Cslib.Complexity.L", "Deterministic logarithmic workspace"),
    "SL": ("space", "Cslib.Complexity.SL", "Symmetric logarithmic space (reducible to USTCON)"),
    "RL": ("space", "Cslib.Complexity.RL", "One-sided-error randomized logarithmic space"),
    "BPL": ("space", "Cslib.Complexity.BPL", "Bounded-error randomized logarithmic space"),
    "NL": ("space", "Cslib.Complexity.NL", "Nondeterministic logarithmic workspace"),
    "P": ("time", "Cslib.Complexity.P", "Deterministic polynomial time"),
    "ZPP": ("rand", "Cslib.Complexity.ZPP", "Zero-error probabilistic polynomial time"),
    "RP": ("rand", "Cslib.Complexity.RP", "One-sided-error randomized polynomial time"),
    "coRP": ("rand", "Cslib.Complexity.coRP", "Complements of RP languages"),
    "BPP": ("rand", "Cslib.Complexity.BPP", "Bounded-error probabilistic polynomial time"),
    "UP": ("nondet", "Cslib.Complexity.UP", "Unambiguous nondeterministic polynomial time (≤ 1 witness)"),
    "NP": ("nondet", "Cslib.Complexity.NP", "Nondeterministic polynomial time"),
    "coNP": ("nondet", "Cslib.Complexity.coNP", "Complements of NP languages"),
    "PCP[log,1]": ("nondet", "Cslib.Complexity.PCP",
                   "Probabilistically checkable proofs: O(log n) random bits, O(1) queries"),
    "NIPZK": ("interactive", "Cslib.Complexity.NIPZK",
              "Noninteractive perfect zero knowledge in the common random string model"),
    "NISZK": ("interactive", "Cslib.Complexity.NISZK",
              "Noninteractive statistical zero knowledge in the common random string model"),
    "MA": ("interactive", "Cslib.Complexity.MA", "Merlin–Arthur one-message proofs"),
    "AM": ("interactive", "Cslib.Complexity.AM", "Arthur–Merlin public-coin proofs"),
    "Σ₂ᵖ": ("ph", "Cslib.Complexity.SigmaP", "Second existential level Σ₂ᵖ of the polynomial hierarchy"),
    "Π₂ᵖ": ("ph", "Cslib.Complexity.PiP", "Second universal level Π₂ᵖ of the polynomial hierarchy"),
    "PH": ("ph", "Cslib.Complexity.PH", "Polynomial-time hierarchy ⋃ₖ Σₖᵖ"),
    "⊕P": ("counting", "Cslib.Complexity.ParityP", "Parity polynomial time (odd witness count)"),
    "BQP": ("quantum", "Cslib.Complexity.BQP", "Bounded-error quantum polynomial time"),
    "QMA": ("quantum", "Cslib.Complexity.QMA", "Quantum Merlin–Arthur"),
    "PP": ("counting", "Cslib.Complexity.PP", "Probabilistic polynomial time (unbounded majority error)"),
    "PostBQP": ("quantum", "Cslib.Complexity.PostBQP", "Postselected bounded-error quantum polynomial time"),
    "P^PP": ("counting", "Cslib.Complexity.PWithPPOracle", "Polynomial time with a PP oracle"),
    "P^#P": ("counting", "Cslib.Complexity.PWithSharpPOracle", "Polynomial time with a #P counting oracle"),
    "PSPACE": ("high", "Cslib.Complexity.PSPACE", "Deterministic polynomial workspace"),
    "IP": ("interactive", "Cslib.Complexity.IP", "Single-prover interactive proofs"),
    "EXP": ("high", "Cslib.Complexity.EXP", "Deterministic exponential time DTIME(2^{poly(n)})"),
    "NEXP": ("high", "Cslib.Complexity.NEXP", "Nondeterministic exponential time NTIME(2^{poly(n)})"),
    "MIP": ("interactive", "Cslib.Complexity.MIP", "Classical multiprover interactive proofs"),
    "EXPSPACE": ("high", "Cslib.Complexity.EXPSPACE", "Deterministic exponential workspace DSPACE(2^{poly(n)})"),
    # Boolean circuits
    "AC⁰": ("circuit", "Cslib.Circuits.Boolean.AC0", "Constant-depth, polynomial-size unbounded fan-in AND/OR/NOT"),
    "AC⁰[2]": ("circuit", "Cslib.Circuits.Boolean.AC0Mod", "AC⁰ augmented with unbounded MOD₂ (parity) gates"),
    "ACC⁰": ("circuit", "Cslib.Circuits.Boolean.ACC0", "AC⁰ augmented with MODₘ gates for arbitrary fixed m"),
    "TC⁰": ("circuit", "Cslib.Circuits.Boolean.TC0", "Constant-depth, polynomial-size threshold circuits"),
    "Formula": ("circuit", "Cslib.Circuits.Boolean.FormulaPoly", "Nonuniform polynomial-size De Morgan Boolean formulas"),
    "NC¹": ("circuit", "Cslib.Circuits.Boolean.NC", "O(log n)-depth, polynomial-size bounded fan-in circuits"),
    "AC¹": ("circuit", "Cslib.Circuits.Boolean.AC", "O(log n)-depth, polynomial-size unbounded fan-in circuits"),
    "NC²": ("circuit", "Cslib.Circuits.Boolean.NC", "O(log² n)-depth, polynomial-size bounded fan-in circuits"),
    "P/poly": ("circuit", "Cslib.Circuits.Boolean.PPoly", "Nonuniform polynomial-size Boolean circuits (= P/poly advice)"),
    # TFNP total search classes
    "EOPL": ("search", "Cslib.Complexity.EOPL", "End of potential line (= PLS ∩ PPAD)"),
    "SOPL": ("search", "Cslib.Complexity.SOPL", "Sink of potential line (= PLS ∩ PPADS)"),
    "PLS": ("search", "Cslib.Complexity.PLS", "Polynomial local search"),
    "PPAD": ("search", "Cslib.Complexity.PPAD", "Polynomial parity argument on directed graphs"),
    "PPADS": ("search", "Cslib.Complexity.PPADS", "PPAD on directed graphs with sinks only"),
    "PPA": ("search", "Cslib.Complexity.PPA", "Polynomial parity argument (undirected degree-≤-2 parity)"),
    "PPP": ("search", "Cslib.Complexity.PPP", "Polynomial pigeonhole principle"),
    "TFNP": ("search", "Cslib.Complexity.TFNP", "Total functional NP search problems"),
    # Algebraic circuit classes
    "VP": ("algebraic", "Cslib.Circuits.Arithmetic.VP",
           "Valiant's p-families computed formally by polynomial-size arithmetic circuits over a field F"),
    "VP̄": ("algebraic", "Cslib.Circuits.Arithmetic.VPBar",
           "Border VP: p-families approximated to arbitrary order over F⟦ε⟧[ε⁻¹] by poly-size circuits"),
    "VNP": ("algebraic", "Cslib.Circuits.Arithmetic.VNP",
            "Valiant's exponential Boolean-hypercube sums of VP p-families over a field F"),
}

FAMILY_LABELS: dict[str, str] = {
    "space": "Logspace",
    "time": "Deterministic P",
    "rand": "Randomized",
    "nondet": "Nondet & PCP",
    "interactive": "Interactive & ZK",
    "ph": "Poly Hierarchy",
    "counting": "Counting",
    "quantum": "Quantum",
    "high": "PSPACE & Exp",
    "circuit": "Boolean Circuits",
    "search": "Total Search",
    "algebraic": "Algebraic Circuits",
}

# Classes equal to their complement, with citation, and symmetric complement pairs.
CO_CLOSED: dict[str, str] = {
    "L": "deterministic; swap accepting and rejecting states",
    "SL": "SL = L (Reingold 2008), which is deterministic",
    "BPL": "the two-sided error bound is symmetric",
    "NL": "Immerman 1988; Szelepcsényi 1987 (NL = coNL)",
    "P": "deterministic; swap accepting and rejecting states",
    "ZPP": "swap the two definite answers",
    "BPP": "the two-sided error bound is symmetric",
    "PH": "each level Σₖᵖ has complement Πₖᵖ ⊆ Σₖ₊₁ᵖ",
    "⊕P": "add one accepting path to flip the witness parity (Papadimitriou–Zachos 1983)",
    "BQP": "the two-sided error bound is symmetric",
    "PP": "Gill 1977, after making the acceptance probability never exactly one half",
    "PostBQP": "PostBQP = PP (Aaronson 2005), or negate the output qubit under identical postselection",
    "P^PP": "deterministic machine with an oracle; negate its final output",
    "P^#P": "deterministic machine with an oracle; negate its final output",
    "PSPACE": "deterministic; swap accepting and rejecting states",
    "IP": "IP = PSPACE (Shamir 1992), which is closed under complement",
    "EXP": "deterministic; swap accepting and rejecting states",
    "EXPSPACE": "deterministic; swap accepting and rejecting states",
}
COMPLEMENT: dict[str, str] = {
    "NP": "coNP", "coNP": "NP",
    "RP": "coRP", "coRP": "RP",
    "Σ₂ᵖ": "Π₂ᵖ", "Π₂ᵖ": "Σ₂ᵖ",
}

# Instances of parametric theorems: (A, relation, B, applied declaration). Every head identifier
# must exist in the doc-gen4 index or the build fails. Optional entries (with a 5th `True` flag)
# are included automatically when their head declaration is present in the index, preserving
# compatibility with minimal unit-test fixtures while activating on the real doc-gen4 index.
EXTRA: list[tuple] = [
    ("NC¹", "subset", "AC¹", "NC_subset_AC 1"),
    ("NC¹", "subset", "NC²", "NC_mono (i := 1) (j := 2)"),
    ("AC¹", "subset", "NC²", "AC_subset_NC_succ 1"),
    ("NC¹", "subset", "P/poly", "NC_subset_PPoly 1"),
    ("NC²", "subset", "P/poly", "NC_subset_PPoly 2"),
    ("AC¹", "subset", "P/poly", "AC_subset_PPoly 1"),
    # Parametric instances activated whenever their theorem is present in the index:
    ("AC⁰", "subset", "AC⁰[2]", "AC0_subset_AC0Mod 2", True),
    ("AC⁰[2]", "subset", "ACC⁰", "AC0Mod_subset_ACC0 2", True),
    ("AC⁰[2]", "ssubset", "ACC⁰", "AC0Mod_ssubset_ACC0 (p := 2)", True),
    ("AC⁰[2]", "subset", "TC⁰", "AC0Mod_subset_TC0 2", True),
    ("AC⁰[2]", "subset", "NC¹", "AC0Mod_subset_NC_one 2", True),
    ("AC⁰[2]", "subset", "AC¹", "AC0Mod_subset_AC_one 2", True),
    ("AC⁰[2]", "subset", "P/poly", "AC0Mod_subset_PPoly 2", True),
    ("Σ₂ᵖ", "subset", "PH", "SigmaP_subset_PH 2", True),
    ("Π₂ᵖ", "subset", "PH", "PiP_subset_PH 2", True),
    ("Σ₂ᵖ", "subset", "PSPACE", "SigmaP_subset_PSPACE 2", True),
    ("Σ₂ᵖ", "subset", "EXP", "SigmaP_subset_EXP 2", True),
    ("Σ₂ᵖ", "subset", "NEXP", "SigmaP_subset_NEXP 2", True),
]

# Two-theorem transport instances: (A, relation, B, primary_decl, transport_decl, display).
# Included when both head declarations exist in the index (for example rewriting `SigmaP 1 = NP`).
COMPOUND_EXTRA: list[tuple[str, str, str, str, str, str]] = [
    ("NP", "subset", "Σ₂ᵖ", "SigmaP_subset_SigmaP_succ", "SigmaP_one",
     "SigmaP_one ▸ SigmaP_subset_SigmaP_succ 1"),
    ("NP", "subset", "Π₂ᵖ", "SigmaP_subset_PiP_succ", "SigmaP_one",
     "SigmaP_one ▸ SigmaP_subset_PiP_succ 1"),
    ("coNP", "subset", "Σ₂ᵖ", "PiP_subset_SigmaP_succ", "PiP_one_eq_coNP",
     "PiP_one_eq_coNP ▸ PiP_subset_SigmaP_succ 1"),
    ("coNP", "subset", "Π₂ᵖ", "PiP_subset_PiP_succ", "PiP_one_eq_coNP",
     "PiP_one_eq_coNP ▸ PiP_subset_PiP_succ 1"),
]

# Unconditional results in the literature: (A, relation, B, cited source). Closed to a fixed point
# under chaining and complements (for UNIFORM).
LITERATURE: list[tuple[str, str, str, str]] = [
    # Uniform classes
    ("L", "subset", "SL", "by definition (deterministic logspace reduces to undirected reachability)"),
    ("SL", "subset", "L", "USTCON ∈ L (Reingold 2008, J. ACM 55(4))"),
    ("L", "subset", "RL", "by definition"),
    ("RL", "subset", "BPL", "by definition (one-sided error is a case of bounded two-sided error)"),
    ("RL", "subset", "NL", "by definition (nonzero acceptance probability yields a nondeterministic path)"),
    ("BPL", "subset", "P", "transition-matrix powering over poly(n) configurations (Gill 1977)"),
    ("NL", "subset", "P", "directed reachability in polynomial time, Arora–Barak Chapter 4"),
    ("P", "subset", "ZPP", "by definition"),
    ("ZPP", "subset", "RP", "Gill 1977"),
    ("RP", "subset", "NP", "Gill 1977"),
    ("RP", "subset", "BPP", "Gill 1977"),
    ("P", "subset", "UP", "a deterministic decider accepts at most the empty witness (Valiant 1976)"),
    ("UP", "subset", "NP", "by definition (Valiant 1976)"),
    ("UP", "subset", "⊕P", "at most one accepting witness: 1 is odd, 0 is even (Papadimitriou–Zachos 1983)"),
    ("NP", "subset", "PCP[log,1]",
     "the PCP theorem (Arora–Safra 1998; Arora–Lund–Motwani–Sudan–Szegedy 1998; Dinur 2007)"),
    ("PCP[log,1]", "subset", "NP",
     "guess the proof assignments touched across all 2^{O(log n)} random strings, Arora–Barak Chapter 11"),
    ("BPP", "subset", "NIPZK",
     "the common random string serves directly as the BPP verifier's coins, with an empty proof"),
    ("NIPZK", "subset", "NISZK", "by definition (zero statistical distance is negligible)"),
    ("NIPZK", "subset", "PP",
     "NIPZK ⊆ coSBP (Dixon–Gayen–Pavan–Vinodchandran, TCC 2020 Theorem 1) ⊆ coPP "
     "(Böhler–Glaßer–Meister, J. CSS 72(6), 2006) = PP (Gill 1977)"),
    ("NISZK", "subset", "AM",
     "the common random string is Arthur's public coin and the proof is Merlin's message "
     "(Goldreich–Sahai–Vadhan 1999)"),
    ("NISZK", "subset", "Σ₂ᵖ",
     "NISZK ⊆ SZK (Goldreich–Sahai–Vadhan 1999) ⊆ AM ∩ coAM (Fortnow 1987; Aiello–Håstad 1991) "
     "⊆ Π₂ᵖ ∩ Σ₂ᵖ (Babai 1985); note NISZK = coNISZK itself is open (GSV99 Thm. 1.3; "
     "Bouland–Chen–Holden–Thaler–Vasudevan 2017)"),
    ("NP", "subset", "MA", "by definition"),
    ("BPP", "subset", "MA", "by definition"),
    ("MA", "subset", "AM", "Babai 1985"),
    ("MA", "subset", "Σ₂ᵖ", "Sipser 1983; Gács; Lautemann 1983; Babai 1985; Zachos–Fürer 1987"),
    ("AM", "subset", "Π₂ᵖ", "Babai 1985; Sipser–Gács–Lautemann (AM ⊆ Π₂ᵖ)"),
    ("NP", "subset", "Σ₂ᵖ", "by definition (Σ₁ᵖ = NP ⊆ Σ₂ᵖ)"),
    ("coNP", "subset", "Σ₂ᵖ", "by definition (Π₁ᵖ = coNP ⊆ Σ₂ᵖ)"),
    ("Σ₂ᵖ", "subset", "PH", "by definition"),
    ("BPP", "subset", "BQP", "Bernstein–Vazirani 1997"),
    ("MA", "subset", "QMA", "by definition"),
    ("BQP", "subset", "QMA", "by definition"),
    ("QMA", "subset", "PP", "Kitaev–Watrous 2000; Marriott–Watrous 2005"),
    ("NP", "subset", "PP", "Gill 1977"),
    ("PP", "subset", "PostBQP", "Aaronson 2005 (Proc. R. Soc. A 461: PostBQP = PP)"),
    ("PostBQP", "subset", "PP", "Aaronson 2005 (Proc. R. Soc. A 461: PostBQP = PP)"),
    ("⊕P", "subset", "P^PP",
     "recover the exact accepting witness count by binary search with a PP oracle and read its parity "
     "(Gill 1977; Papadimitriou–Zachos 1983)"),
    ("PP", "subset", "P^PP", "one oracle query"),
    ("P^PP", "subset", "P^#P", "simulate each PP threshold query using a #P count"),
    ("P^#P", "subset", "P^PP", "binary search for each #P witness count using PP threshold queries"),
    ("PH", "subset", "P^#P", "Toda's theorem (Toda 1991, SIAM J. Comput. 20(5))"),
    ("P^#P", "subset", "PSPACE", "counting accepting witnesses by enumeration, Arora–Barak Chapter 17"),
    ("PSPACE", "subset", "IP", "Shamir 1992 (J. ACM 39(4)); Lund–Fortnow–Karloff–Nisan 1992"),
    ("IP", "subset", "PSPACE", "evaluating the interaction tree in polynomial space, Arora–Barak Chapter 8"),
    ("PSPACE", "subset", "EXP", "counting configurations, Arora–Barak Chapter 4"),
    ("EXP", "subset", "NEXP", "by definition"),
    ("NEXP", "subset", "MIP", "Babai–Fortnow–Lund 1991 (Comput. Complex. 1(1): MIP = NEXP)"),
    ("MIP", "subset", "NEXP",
     "guess exponentially large deterministic prover strategies and verify in NEXP (Fortnow–Rompel–Sipser 1994)"),
    ("NEXP", "subset", "EXPSPACE",
     "trying every certificate in turn, reusing workspace, Arora–Barak Chapter 4"),
    ("PSPACE", "not_subset", "NL",
     "NL ⊆ SPACE(log² n) (Savitch 1970) ⊊ PSPACE by the space hierarchy theorem "
     "(Stearns–Hartmanis–Lewis 1965)"),
    ("PSPACE", "not_subset", "BPL",
     "BPL ⊆ SPACE(log^{3/2} n) (Saks–Zhou 1999) ⊊ PSPACE by the space hierarchy theorem "
     "(Stearns–Hartmanis–Lewis 1965)"),
    ("EXPSPACE", "not_subset", "PSPACE",
     "space hierarchy theorem (Stearns–Hartmanis–Lewis 1965)"),
    ("EXP", "not_subset", "P", "deterministic time hierarchy theorem (Hartmanis–Stearns 1965), Arora–Barak Ch. 3"),
    ("NEXP", "not_subset", "NP",
     "nondeterministic time hierarchy theorem (Cook 1973; Seiferas–Fischer–Meyer 1978; Žák 1983)"),
    ("NEXP", "not_subset", "coNP",
     "NEXP ⊆ coNP would give NP ⊆ coNP, so NP = coNP ⊇ NEXP, contradicting NP ⊊ NEXP"),
    # Nonuniform Boolean circuit classes
    ("AC⁰", "subset", "AC⁰[2]", "by definition (MOD₂ gates allowed)"),
    ("AC⁰[2]", "subset", "ACC⁰", "by definition (MOD₂ is a case of MODₘ)"),
    ("ACC⁰", "subset", "TC⁰", "each MODₘ gate is an exact-count combination of threshold gates"),
    ("TC⁰", "subset", "Formula",
     "iterated addition/majority in O(log n) fan-in-2 depth, unfolded to a polynomial-size formula"),
    ("Formula", "subset", "NC¹",
     "depth-balancing Boolean formulas (Spira 1971; Brent 1974)"),
    ("NC¹", "subset", "Formula",
     "unfolding an O(log n)-depth fan-in-2 circuit into a tree of size 2^{O(log n)} = poly(n)"),
    ("NC¹", "subset", "AC¹", "by definition (fan-in 2 is a case of unbounded fan-in)"),
    ("AC¹", "subset", "NC²", "replace each unbounded AND/OR gate by a balanced O(log n)-depth binary tree"),
    ("NC²", "subset", "P/poly", "by definition"),
    ("AC⁰[2]", "not_subset", "AC⁰",
     "PARITY ∉ AC⁰ (Furst–Saxe–Sipser 1984; Ajtai 1983; Yao 1985; Håstad 1986)"),
    ("ACC⁰", "not_subset", "AC⁰[2]",
     "MOD₃ ∉ AC⁰[2] (Razborov 1987; Smolensky 1987)"),
    # Total search classes (TFNP)
    ("EOPL", "subset", "SOPL", "Fearnley–Gordon–Mehta–Savić 2020 (J. CSS 114)"),
    ("EOPL", "subset", "PPAD", "Fearnley–Gordon–Mehta–Savić 2020; Göös–Hollender–Jain–Maystre–Pires–Robere–Tao 2022"),
    ("SOPL", "subset", "PLS", "Fearnley–Gordon–Mehta–Savić 2020; Göös et al. 2022 (SOPL = PLS ∩ PPADS)"),
    ("SOPL", "subset", "PPADS", "Fearnley–Gordon–Mehta–Savić 2020; Göös et al. 2022"),
    ("PPAD", "subset", "PPADS", "Papadimitriou 1994 (J. CSS 48(3))"),
    ("PPAD", "subset", "PPA", "Papadimitriou 1994 (ignore edge orientations)"),
    ("PPADS", "subset", "PPP", "Papadimitriou 1994 (directed sink search reduces to pigeonhole collision)"),
    ("PLS", "subset", "TFNP", "Johnson–Papadimitriou–Yannakakis 1988"),
    ("PPA", "subset", "TFNP", "Papadimitriou 1994"),
    ("PPP", "subset", "TFNP", "Papadimitriou 1994"),
    # Algebraic circuit classes (formal polynomial families over an arbitrary field F)
    ("VP", "subset", "VNP", "Valiant 1979; Bürgisser 2000 Chapter 2 (empty Boolean hypercube sum)"),
    ("VP", "subset", "VP̄", "exact arithmetic circuits approximate with constant error order 0 (Bürgisser 2004)"),
    ("VNP", "not_subset", "VP",
     "VP F ⊊ VNP F over every field F via HC_m ∉ VP F ([AnthropicVPVNP2026], Theorem M.3 & Corollary M.4; "
     "2026 AI-authored manuscript and Lean 4 formalization, not checked by a human mathematician)"),
]

GRID_SPECS = [
    ("uniform", "Uniform classes", UNIFORM,
     "Bit-string languages at `encBits` (most proved inclusion theorems are polymorphic over every "
     "injective encoding `enc : α ↪ List Bool`; hierarchy separations hold at `encBits`). Interactive "
     "`SZK` is not yet defined in `CslibFrontier`; noninteractive `NIPZK` and `NISZK` (CRS model) are included."),
    ("circuit", "Nonuniform Boolean circuits", CIRCUIT,
     "Nonuniform circuit families on `{0, 1}ⁿ`, kept separate from uniform classes because nonuniform "
     "`AC⁰` already decides undecidable unary languages. Includes Furst–Saxe–Sipser (`AC⁰ ⊊ AC⁰[2]`), "
     "Razborov–Smolensky (`AC⁰[2] ⊊ ACC⁰`), and Spira formula balancing (`Formula = NC¹`)."),
    ("tfnp", "Total search (TFNP)", TFNP_GRID,
     "Syntactic subclasses of `TFNP` total search problems under polynomial-time search reductions. "
     "The library also proves the collapse characterizations `EOPL = PLS ∩ PPAD` (`EOPL_eq_PLS_inter_PPAD`) "
     "and `SOPL = PLS ∩ PPADS` (`SOPL_eq_PLS_inter_PPADS`); black-box oracle separations leave all reverse "
     "unconditional inclusions open."),
    ("algebraic", "Algebraic & fine-grained", ALGEBRAIC,
     "Valiant's algebraic complexity classes `VP F`, border `VP̄ F`, and `VNP F` of formal `p`-families "
     "over an arbitrary field `F` (`arithSignature F`: fan-in-2 `+`, `×`, and field constants, counting all "
     "gates), paired below with the library's formalized fine-grained `k`-SAT and `#k`-SAT endpoints. "
     "Note on provenance: `[AnthropicVPVNP2026]` (AI-authored paper and Lean 4 formalization, commit "
     "`11b6c7e3c9`, 2026-11-23) and `[OpenAI2026ETH]` (2026 manuscript, rev. `7ef5c0cc5c`, 2026-10-25) are "
     "machine-checked in Lean 4 here and have not been peer-reviewed by human mathematicians."),
]

# Legacy 2-tuple list kept for backward compatibility with callers and tests.
GRIDS = [(title, grid) for _, title, grid, _ in GRID_SPECS]

# Verified algebraic lower bounds and fine-grained refutations surfaced in the Algebraic & Fine-Grained tab.
# (group, headline_label, full_declaration, model_and_scope, source_note)
FRONTIER_HIGHLIGHTS: list[tuple[str, str, str, str, str]] = [
    ("Algebraic separation", "VP F ⊂ VNP F (all fields)",
     "Cslib.Circuits.Arithmetic.VP_ssubset_VNP",
     "Strict containment over every field `F : Type u` in every universe; witnessed by the Hamiltonian "
     "cycle polynomial family `hcFamily F ∈ VNP F \\ VP F` under formal polynomial evaluation.",
     "[AnthropicVPVNP2026] Corollary M.4, p. 62 (AI-authored, not checked by a human mathematician)"),
    ("Algebraic lower bound", "Superpolynomial HC_m & PERM_m lower bound",
     "Cslib.Circuits.Arithmetic.size_gt_of_charP",
     "For `p = 0` or prime `p`, `∃ m₀`, over every field of `CharP F p` and `m ≥ m₀`, every arithmetic "
     "circuit computing `HC_m` (and `PERM_m` when `p ≠ 2`) has size `> m ^ ((log₂ m)^{1/3} / 1600²)`.",
     "[AnthropicVPVNP2026] Theorem M.3, p. 61 (AI-authored, not checked by a human mathematician)"),
    ("Algebraic membership", "detFamily F ∈ VP F, permFamily F ∈ VNP F, hcFamily F ∈ VNP F",
     "Cslib.Circuits.Arithmetic.detFamily_mem_VP",
     "Canonical algebraic upper bounds (`detFamily_mem_VP`, `permFamily_mem_VNP`, `hcFamily_mem_VNP`) "
     "and border closure (`VP_subset_VPBar`) over commutative rings/fields.",
     "[Valiant1979Algebra]; [Burgisser2000] Ch. 2; [AnthropicVPVNP2026]"),
    ("Fine-grained refutation", "¬ETH (Exponential Time Hypothesis refuted)",
     "Cslib.Complexity.CountingNativeEndpoint.not_ETH",
     "Unconditional refutation of `Cslib.Complexity.ETH` on native multi-tape Turing machines over "
     "`encCNF`: `ThreeSAT` is decidable in time `O(2^{δ n} · poly(|encCNF φ|))` for every `δ > 0`.",
     "[OpenAI2026ETH] §§3–6 & Appendices A–B (interpolation scale; not peer reviewed; excludes sharper App. D)"),
    ("Fine-grained refutation", "¬SETH & sₖ = 0 for all k",
     "Cslib.Complexity.CountingNativeEndpoint.not_SETH",
     "Paired with `satExponent_eq_zero` and `decidableInSubexpTime_KSAT`: for every fixed clause width `k`, "
     "`KSAT k` runs in subexponential native multi-tape time and polynomial workspace.",
     "[OpenAI2026ETH] §§3–6 & Appendices A–B (not peer reviewed)"),
    ("Fine-grained counting", "¬#ETH, ¬#SETH, ¬SingleETH, ¬Single#ETH",
     "Cslib.Complexity.not_SharpETH",
     "Derived from `CountingNativeEndpoint.exists_declaredCounter` on `encPair encUnary encCNF` and "
     "`SharpDeclaredKSAT` on `encDeclaredCNF`: one single multi-tape machine counts `k`-CNF models in "
     "`2^{o(n)} · poly(L)` time (`sharpSatExponent k = 0`).",
     "[OpenAI2026ETH] §§3–6 & Appendices A–B (not peer reviewed)"),
    ("Fine-grained gap & rand", "¬GapETH, ¬rGapETH, ¬rETH, ¬rSETH",
     "Cslib.Complexity.not_GapETH",
     "Vanishing randomized and perfect-completeness gap SAT exponents (`rpSatExponent`, `rSatExponent`, "
     "`gapSatExponent (GapKSATSpec.perfect k s)`) on native machines over `encCNF`.",
     "[OpenAI2026ETH] §§3–6 & Appendices A–B via classical fine-grained hierarchy (not peer reviewed)"),
    ("Word-RAM transfer", "Subexponential k-SAT on logarithmic-word Word RAM",
     "Cslib.WordRAM.uniformDecidableInTimeLogWord_KSAT",
     "Carries `exists_decidableInTimeAndSpace_KSAT` (which preserves polynomial workspace) to one fixed "
     "Word-RAM program over `Basis.additive` reading bits of `encCNF φ` at word width `O(log L)`.",
     "[OpenAI2026ETH] + `WordRAM/OfTuring/Space.lean`"),
]

RELATIONS = ("not_subset", "ssubset", "subset", "eq")
SYMBOL = {"subset": "⊆", "ssubset": "⊊", "eq": "=", "not_subset": "⊄"}


def _is_top_level_class_theorem(full_name: str) -> bool:
    parts = full_name.split(".")
    return len(parts) >= 2 and parts[-2] in ALLOWED_PARENTS


def load_theorems(index: dict) -> dict[str, tuple[str, str]]:
    """Short theorem name -> (full name, link relative to this page), from a doc-gen4 index.

    Restricts to top-level class namespaces (`ALLOWED_PARENTS`) so dot-notation helpers on
    predicates such as `IsVNPComplete.VNP_subset_VP` are never mistaken for unconditional theorems.
    When several qualifying theorems share a short name, the alphabetically first full name wins.
    """
    found: dict[str, tuple[str, str]] = {}
    declarations = index.get("declarations", {})
    for name in sorted(declarations):
        info = declarations[name]
        link = info.get("docLink", "")
        if info.get("kind") != "theorem" or not link.startswith(LOCAL_PREFIXES):
            continue
        if not _is_top_level_class_theorem(name):
            continue
        found.setdefault(name.rsplit(".", 1)[-1], (name, "../" + link.removeprefix("./")))
    return found


def load_exact_links(index: dict) -> dict[str, str]:
    """Full declaration name -> relative doc-gen4 URL for local declarations of any kind."""
    out: dict[str, str] = {}
    for name, info in index.get("declarations", {}).items():
        link = info.get("docLink", "")
        if link.startswith(LOCAL_PREFIXES):
            out[name] = "../" + link.removeprefix("./")
    return out


def library_facts(grid: dict[str, str], theorems: dict[str, tuple[str, str]]):
    """`(A, relation, B, declaration)` for every library theorem between classes of `grid`."""
    label = {token: name for name, token in grid.items()}
    pattern = re.compile(r"(.+?)_(%s)_(.+)$" % "|".join(RELATIONS))
    facts = []
    for name in sorted(theorems):
        match = pattern.fullmatch(name)
        if match and match[1] in label and match[3] in label:
            facts.append((label[match[1]], match[2], label[match[3]], name))
    for entry in EXTRA:
        a, relation, b, applied = entry[:4]
        optional = len(entry) > 4 and bool(entry[4])
        if a in grid and b in grid:
            name = applied.split()[0]
            if name not in theorems:
                if optional:
                    continue
                raise ValueError(f"`{name}` (in EXTRA) is not a theorem in the declaration index")
            facts.append((a, relation, b, applied))
    for a, relation, b, primary, transport, display in COMPOUND_EXTRA:
        if a in grid and b in grid and primary in theorems and transport in theorems:
            facts.append((a, relation, b, display))
    return facts


def _co_partner(x: str) -> str | None:
    return x if x in CO_CLOSED else COMPLEMENT.get(x)


def _co_reason(x: str) -> str:
    if x in CO_CLOSED:
        return f"{x} = co({x}) ({CO_CLOSED[x]})"
    partner = COMPLEMENT.get(x)
    return f"co({x}) = {partner}" if partner else ""


def close_with_witnesses(nodes, facts, complements: bool):
    """Close `facts` under transitivity, outward non-inclusion propagation, and optional
    complements, returning `(sub_wit, non_wit)`:

    * `sub_wit[(a, b)]`: shortest list of atomic inclusion step dicts proving `a ⊆ b` (`[]` if `a == b`).
    * `non_wit[(a, b)]`: dict `{"z", "y", "base", "left", "right"}` proving `a ⊄ b` via `z ⊄ y`,
      `z ⊆ a` (`left`), and `b ⊆ y` (`right`).
    """
    node_set = set(nodes)
    # Atomic edges: (u, v) -> step dict (prefer = and ⊊ over ⊆ when multiple direct facts exist).
    edge_rank = {"eq": 0, "ssubset": 1, "subset": 2, "complement": 3}
    edges: dict[tuple[str, str], dict] = {}
    base_non: dict[tuple[str, str], dict] = {}

    def add_edge(u: str, v: str, step: dict, rank: int) -> bool:
        if u == v or u not in node_set or v not in node_set:
            return False
        cur = edges.get((u, v))
        if cur is None or rank < cur["_rank"]:
            edges[(u, v)] = {**step, "_rank": rank}
            return cur is None
        return False

    def add_base_non(z: str, y: str, step: dict) -> bool:
        if z not in node_set or y not in node_set or (z, y) in base_non:
            return False
        base_non[(z, y)] = step
        return True

    for fact in facts:
        a, relation, b = fact[0], fact[1], fact[2]
        label = fact[3] if len(fact) > 3 else ""
        if relation in ("subset", "ssubset", "eq"):
            add_edge(a, b, {"kind": "direct", "lhs": a, "rel": relation, "rhs": b, "ref": label},
                     edge_rank[relation])
        if relation == "eq":
            add_edge(b, a, {"kind": "direct", "lhs": b, "rel": "eq", "rhs": a, "ref": label,
                            "stated": f"{a} = {b}"}, edge_rank["eq"])
        if relation == "ssubset":
            add_base_non(b, a, {"kind": "ssubset", "lhs": b, "rel": "not_subset", "rhs": a,
                                "ref": label, "stated": f"{a} ⊊ {b}"})
        if relation == "not_subset":
            add_base_non(a, b, {"kind": "direct", "lhs": a, "rel": "not_subset", "rhs": b,
                                "ref": label})

    def shortest_paths() -> dict[tuple[str, str], list[dict]]:
        adj: dict[str, list[tuple[str, dict]]] = {n: [] for n in nodes}
        for (u, v), st in edges.items():
            clean = {k: val for k, val in st.items() if k != "_rank"}
            adj[u].append((v, clean))
        paths: dict[tuple[str, str], list[dict]] = {}
        for src in nodes:
            paths[(src, src)] = []
            q: deque[str] = deque([src])
            while q:
                cur = q.popleft()
                cur_path = paths[(src, cur)]
                for nxt, step in adj[cur]:
                    if (src, nxt) not in paths:
                        paths[(src, nxt)] = cur_path + [step]
                        q.append(nxt)
        return paths

    sub_wit = shortest_paths()
    if complements:
        # Close inclusions under complements and transitivity to a mutual fixed point, so classes
        # proved equal to NP (such as PCP[log,1]) inherit complement consequences cleanly.
        while True:
            added = False
            for (a, b), chain in list(sub_wit.items()):
                if a == b:
                    continue
                ca, cb = _co_partner(a), _co_partner(b)
                if ca and cb and ca in node_set and cb in node_set and (ca, cb) not in sub_wit:
                    step = {
                        "kind": "complement",
                        "lhs": ca,
                        "rel": "subset",
                        "rhs": cb,
                        "from_lhs": a,
                        "from_rhs": b,
                        "why": f"{_co_reason(a)}; {_co_reason(b)}",
                        "via": chain if len(chain) > 1 else [],
                        "ref": chain[0]["ref"] if len(chain) == 1 else "",
                    }
                    if add_edge(ca, cb, step, edge_rank["complement"]):
                        added = True
            if not added:
                break
            sub_wit = shortest_paths()

    def compute_non() -> dict[tuple[str, str], dict]:
        out: dict[tuple[str, str], dict] = {}
        # Prefer direct base non-inclusions first, then minimize total inclusion chain length.
        for (z, y), base in base_non.items():
            out[(z, y)] = {"z": z, "y": y, "base": base, "left": [], "right": []}
        for a in nodes:
            for b in nodes:
                if (a, b) in out:
                    continue
                best = None
                best_cost = 10**9
                for (z, y), base in base_non.items():
                    left = sub_wit.get((z, a))
                    right = sub_wit.get((b, y))
                    if left is not None and right is not None:
                        cost = len(left) + len(right) + (1 if base["kind"] == "complement" else 0)
                        if cost < best_cost:
                            best_cost = cost
                            best = {"z": z, "y": y, "base": base, "left": left, "right": right}
                if best is not None:
                    out[(a, b)] = best
        return out

    non_wit = compute_non()
    if complements:
        while True:
            added = False
            for (a, b), wit in list(non_wit.items()):
                ca, cb = _co_partner(a), _co_partner(b)
                if ca and cb and ca in node_set and cb in node_set and (ca, cb) not in non_wit:
                    if add_base_non(ca, cb, {
                        "kind": "complement",
                        "lhs": ca,
                        "rel": "not_subset",
                        "rhs": cb,
                        "from_lhs": a,
                        "from_rhs": b,
                        "why": f"{_co_reason(a)}; {_co_reason(b)}",
                        "ref": wit["base"].get("ref", ""),
                    }):
                        added = True
            if not added:
                break
            non_wit = compute_non()

    return sub_wit, non_wit


def close(nodes, facts, complements: bool):
    """Inclusions and non-inclusions implied by `facts`."""
    sub_wit, non_wit = close_with_witnesses(nodes, facts, complements=complements)
    return set(sub_wit), set(non_wit)


def hasse_reduction(
    nodes: list[str],
    proved: dict[tuple[str, str], list[dict]],
    refuted: dict[tuple[str, str], dict],
    known: dict[tuple[str, str], list[dict]],
    false: dict[tuple[str, str], dict],
) -> dict:
    """Compute quotient equivalence clusters and transitive-reduction Hasse edges for `nodes`."""
    # Group literature-equivalent classes in grid order, naming the first as canonical representative.
    rep: dict[str, str] = {}
    clusters: list[dict] = []
    for a in nodes:
        if a in rep:
            continue
        members = [b for b in nodes if (a, b) in known and (b, a) in known]
        for b in members:
            rep[b] = a
        # Check whether all pairwise equalities inside the cluster are proved in the library.
        all_eq_proved = all((x, y) in proved and (y, x) in proved
                            for x in members for y in members if x != y)
        fam = CLASS_META.get(a, ("time", "", ""))[0]
        clusters.append({
            "id": a,
            "members": members,
            "family": fam,
            "eqProved": all_eq_proved,
        })

    cids = [c["id"] for c in clusters]
    strict = {(u, v) for u in cids for v in cids if u != v and (u, v) in known}
    covers = []
    for u in cids:
        for v in cids:
            if (u, v) not in strict:
                continue
            if any((u, w) in strict and (w, v) in strict for w in cids if w not in (u, v)):
                continue
            # Check if ANY member pair (x in u, y in v) is proved in the library.
            u_mem = next(c["members"] for c in clusters if c["id"] == u)
            v_mem = next(c["members"] for c in clusters if c["id"] == v)
            best_pair = (u, v)
            status = "known"
            for x in u_mem:
                for y in v_mem:
                    if (x, y) in proved:
                        chain = proved[(x, y)]
                        if len(chain) == 1:
                            best_pair = (x, y)
                            status = "direct"
                            break
                        if status == "known":
                            best_pair = (x, y)
                            status = "chained"
                if status == "direct":
                    break
            sep = "proved" if any((y, x) in refuted for x in u_mem for y in v_mem) else (
                "known" if any((y, x) in false for x in u_mem for y in v_mem) else "open"
            )
            covers.append({
                "from": u,
                "to": v,
                "cellFrom": best_pair[0],
                "cellTo": best_pair[1],
                "status": status,
                "sep": sep,
            })

    # Minimal proved strict separations (v ⊄ u with u ⊆ v): show no redundant consequence.
    min_seps = []
    cand_seps = [(u, v) for u in cids for v in cids if u != v and (v, u) in refuted]
    for u, v in cand_seps:
        # (u, v) means v ⊄ u; stronger witness has smaller v (v' ⊆ v) and larger u (u ⊆ u').
        dominated = any(
            (u2, v2) != (u, v) and (v2, v) in known and (u, u2) in known
            for u2, v2 in cand_seps
        )
        if not dominated and (u, v) in known:
            min_seps.append({"low": u, "high": v})

    # Longest-path layering from minimal elements (rank 0 = smallest classes).
    rank: dict[str, int] = {u: 0 for u in cids}
    changed = True
    while changed:
        changed = False
        for e in covers:
            if rank[e["to"]] < rank[e["from"]] + 1:
                rank[e["to"]] = rank[e["from"]] + 1
                changed = True
    for c in clusters:
        c["rank"] = rank[c["id"]]

    return {"clusters": clusters, "edges": covers, "separations": min_seps}


def _decl_tokens(applied: str) -> list[str]:
    """Extract primary theorem token (supporting `A ▸ B args` compound entries)."""
    if "▸" in applied:
        lhs, rhs = [s.strip() for s in applied.split("▸", 1)]
        return [rhs.split()[0], lhs.split()[0]]
    return [applied.split()[0]]


def _enrich_lib_step(step: dict, theorems: dict[str, tuple[str, str]]) -> dict:
    ref = step.get("ref", "")
    out = {"lhs": step["lhs"], "rel": SYMBOL.get(step["rel"], step["rel"]), "rhs": step["rhs"]}
    if step.get("stated"):
        out["stated"] = step["stated"]
    if ref:
        toks = _decl_tokens(ref)
        primary = toks[0]
        if primary in theorems:
            full, href = theorems[primary]
            if "▸" in ref:
                out["decl"] = ref
                if len(toks) > 1 and toks[1] in theorems:
                    out["auxDecl"] = theorems[toks[1]][0]
                    out["auxHref"] = theorems[toks[1]][1]
            else:
                out["decl"] = full + ref[len(primary):]
            out["href"] = href
    return out


def _enrich_lit_step(step: dict) -> dict:
    out = {
        "kind": step["kind"],
        "lhs": step["lhs"],
        "rel": SYMBOL.get(step["rel"], step["rel"]),
        "rhs": step["rhs"],
    }
    if step.get("ref"):
        out["source"] = step["ref"]
    if step.get("stated"):
        out["stated"] = step["stated"]
    if step.get("why"):
        out["why"] = step["why"]
        out["from"] = f"{step['from_lhs']} {out['rel']} {step['from_rhs']}"
    if step.get("via"):
        out["via"] = [_enrich_lit_step(s) for s in step["via"]]
    return out


def _enrich_non(wit: dict, theorems: dict[str, tuple[str, str]] | None) -> dict:
    enrich = (lambda s: _enrich_lib_step(s, theorems)) if theorems is not None else _enrich_lit_step
    return {
        "z": wit["z"],
        "y": wit["y"],
        "base": enrich(wit["base"]),
        "left": [enrich(s) for s in wit["left"]],
        "right": [enrich(s) for s in wit["right"]],
    }


def inline(text: str) -> str:
    """Escape `text`, rendering `code` spans."""
    return re.sub(r"`([^`]+)`", r"<code>\1</code>", html.escape(text, quote=False))


def mark(css: str, text: str, title: str, a: str, b: str, status: str,
         href: str | None = None) -> str:
    attrs = (f'class="{css}" data-a="{html.escape(a)}" data-b="{html.escape(b)}" '
             f'data-status="{status}" title="{html.escape(title)}"')
    if href:
        return f'<td {attrs}><a href="{html.escape(href)}">{text}</a></td>'
    return f"<td {attrs}>{text}</td>"


def build_grid(tab_id: str, title: str, grid: dict[str, str], intro: str,
               theorems: dict[str, tuple[str, str]], exact_links: dict[str, str],
               problems: list[str]) -> tuple[str, dict]:
    nodes = list(grid)
    facts = library_facts(grid, theorems)

    def href(declaration: str) -> str:
        return theorems[_decl_tokens(declaration)[0]][1]

    direct: dict[tuple[str, str], str] = {}
    direct_non: dict[tuple[str, str], str] = {}
    for a, relation, b, declaration in facts:
        if relation == "not_subset":
            direct_non.setdefault((a, b), declaration)
            continue
        # Prefer `eq` and `ssubset` declarations over plain `subset` when linking direct cells.
        if relation in ("eq", "ssubset") or (a, b) not in direct:
            direct[(a, b)] = declaration
        if relation == "eq":
            direct[(b, a)] = declaration
        if relation == "ssubset":
            direct_non.setdefault((b, a), declaration)

    proved, refuted = close_with_witnesses(nodes, facts, complements=False)
    literature = [f for f in LITERATURE if f[0] in grid and f[2] in grid]
    known, false = close_with_witnesses(nodes, literature, complements=grid is UNIFORM)

    # Guard against internal inconsistency in the literature table itself.
    for pair in set(known) & set(false):
        problems.append(f"{pair[0]} vs {pair[1]}: literature layer both proves and refutes inclusion")

    cells_data: dict[str, dict] = {}
    counts = {"proved": 0, "eq": 0, "chained": 0, "refuted": 0, "refuted_chained": 0,
              "known": 0, "false": 0, "open": 0}
    rows = []
    for a in nodes:
        fam_a = CLASS_META.get(a, ("time", "", ""))[0]
        cells = [f'<th scope="row" data-cls="{html.escape(a)}" data-fam="{fam_a}">'
                 f"{html.escape(a)}</th>"]
        for b in nodes:
            pair = (a, b)
            key = f"{a}:{b}"
            if (pair in proved and pair not in known) or (pair in refuted and pair not in false):
                problems.append(f"{a} vs {b}: the library proves what the literature layer does not")
            if a == b:
                cells.append(f'<td class="same" data-a="{html.escape(a)}" '
                             f'data-b="{html.escape(b)}" data-status="same">·</td>')
            elif pair in proved:
                is_eq = (b, a) in proved
                is_dir = pair in direct
                text = "=" if is_eq else ("✓" if is_dir else "✓*")
                status = "eq" if is_eq else ("proved" if is_dir else "chained")
                counts[status] += 1
                entry: dict = {
                    "s": status,
                    "m": text,
                    "chain": [_enrich_lib_step(s, theorems) for s in proved[pair]],
                }
                if is_eq:
                    entry["rev"] = [_enrich_lib_step(s, theorems) for s in proved[(b, a)]]
                if (b, a) in refuted:
                    entry["strict"] = True
                elif (b, a) in false:
                    entry["litStrict"] = True
                cells_data[key] = entry
                if is_dir:
                    cells.append(mark("proved", text, f"{a} ⊆ {b}: {direct[pair]} (click for derivation)",
                                      a, b, status, href(direct[pair])))
                else:
                    cells.append(mark("chained", text,
                                      f"{a} ⊆ {b}, in {len(proved[pair])} proved steps (click to inspect)",
                                      a, b, status))
            elif pair in refuted:
                is_dir = pair in direct_non
                text = "✗" if is_dir else "✗*"
                status = "refuted" if is_dir else "refuted_chained"
                counts[status] += 1
                cells_data[key] = {"s": status, "m": text, "non": _enrich_non(refuted[pair], theorems)}
                if is_dir:
                    cells.append(mark("refuted", "✗",
                                      f"{a} ⊄ {b}: {direct_non[pair]} (click for derivation)",
                                      a, b, status, href(direct_non[pair])))
                else:
                    cells.append(mark("refuted chained", "✗*",
                                      f"{a} ⊄ {b}, propagated from {refuted[pair]['z']} ⊄ {refuted[pair]['y']}",
                                      a, b, status))
            elif pair in known:
                counts["known"] += 1
                entry = {
                    "s": "known",
                    "m": "(✓)",
                    "litChain": [_enrich_lit_step(s) for s in known[pair]],
                }
                if (b, a) in known:
                    entry["litEq"] = True
                    entry["litRev"] = [_enrich_lit_step(s) for s in known[(b, a)]]
                cells_data[key] = entry
                cells.append(mark("known", "(✓)",
                                  f"{a} ⊆ {b}: known in literature, open formalization target",
                                  a, b, "known"))
            elif pair in false:
                counts["false"] += 1
                cells_data[key] = {"s": "false", "m": "(✗)", "litNon": _enrich_non(false[pair], None)}
                cells.append(mark("false", "(✗)",
                                  f"{a} ⊄ {b}: known non-inclusion, open formalization target",
                                  a, b, "false"))
            else:
                counts["open"] += 1
                rev_state = ("proved" if (b, a) in proved else
                             "known" if (b, a) in known else
                             "refuted" if (b, a) in refuted else
                             "false" if (b, a) in false else "open")
                cells_data[key] = {"s": "open", "m": "?", "converse": rev_state}
                cells.append(mark("open", "?", f"{a} ⊆ {b}: open problem in complexity theory",
                                  a, b, "open"))
        rows.append(f'<tr data-row="{html.escape(a)}">' + "".join(cells) + "</tr>")

    head = ('<tr><th scope="col">⊆</th>'
            + "".join(f'<th scope="col" data-cls="{html.escape(b)}">{html.escape(b)}</th>'
                      for b in nodes) + "</tr>")
    used = sorted({(a, r, b, d) for a, r, b, d in facts},
                  key=lambda f: (nodes.index(f[0]), nodes.index(f[2]), f[3]))
    theorem_rows = []
    for a, relation, b, declaration in used:
        prim = _decl_tokens(declaration)[0]
        full = theorems[prim][0]
        shown = declaration if "▸" in declaration else full + declaration[len(prim):]
        theorem_rows.append(
            f"<tr><td>{html.escape(f'{a} {SYMBOL[relation]} {b}')}</td>"
            f'<td><a href="{html.escape(href(declaration))}"><code>{html.escape(shown)}</code>'
            "</a></td></tr>")

    extra_html = ""
    if tab_id == "algebraic":
        cards = []
        for group, headline, full_decl, scope, source in FRONTIER_HIGHLIGHTS:
            link = exact_links.get(full_decl)
            decl_html = (f'<a href="{html.escape(link)}"><code>{html.escape(full_decl)}</code></a>'
                         if link else f"<code>{html.escape(full_decl)}</code>")
            cards.append(
                f'<article class="zoo-highlight">'
                f'<div class="zoo-hl-tag">{html.escape(group)}</div>'
                f'<h3>{html.escape(headline)}</h3>'
                f'<div class="zoo-hl-decl">{decl_html}</div>'
                f'<p>{inline(scope)}</p>'
                f'<div class="zoo-hl-src">Source: {inline(source)}</div>'
                f"</article>"
            )
        extra_html = f"""<h3>Algebraic lower bounds &amp; fine-grained hypothesis refutations</h3>
<p class="zoo-note">Formalized theorems on arithmetic circuit size and parameterized
<code>k</code>-SAT / <code>#k</code>-SAT complexity, with exact machine models, encodings, and
source-verification status.</p>
<div class="zoo-highlights">{"".join(cards)}</div>"""

    total_pairs = len(nodes) * (len(nodes) - 1)
    formalized = (counts["proved"] + counts["eq"] + counts["chained"]
                  + counts["refuted"] + counts["refuted_chained"])
    targets = counts["known"] + counts["false"]
    section_html = f"""<section class="zoo-panel" id="panel-{tab_id}" data-tab="{tab_id}">
<div class="zoo-panel-head">
  <h2>{html.escape(title)}</h2>
  <div class="zoo-kpis">
    <span class="zoo-kpi"><b>{len(nodes)}</b> classes</span>
    <span class="zoo-kpi"><b>{len(used)}</b> direct theorems</span>
    <span class="zoo-kpi"><b>{formalized}</b>/{total_pairs - counts["open"]} decided pairs proved</span>
    <span class="zoo-kpi"><b>{targets}</b> open targets</span>
    <span class="zoo-kpi"><b>{counts["open"]}</b> open in literature</span>
  </div>
</div>
<p class="zoo-note">{inline(intro)}</p>
<div class="zoo-hasse-box" data-hasse="{tab_id}">
  <div class="zoo-hasse-bar">
    <span class="zoo-hasse-title">Interactive Hasse diagram (smaller at bottom → larger at top)</span>
    <span class="zoo-hasse-legend">
      <span><i class="swatch sw-solid"></i> proved inclusion</span>
      <span><i class="swatch sw-dashed"></i> unformalized <code>(✓)</code></span>
      <span><i class="swatch sw-sep"></i> proved strict <code>⊊</code></span>
    </span>
  </div>
  <div class="zoo-hasse-svg" id="hasse-{tab_id}" role="region" aria-label="{html.escape(title)} Hasse diagram"></div>
  <div class="zoo-family-bar" id="fam-{tab_id}"></div>
</div>
<p class="grid-caption">Row class ⊆ column class — click any cell to inspect its theorem or literature derivation chain.</p>
<div class="table-scroll grid-scroll"><table class="grid" data-grid="{tab_id}">
<thead>{head}</thead>
<tbody>
{chr(10).join(rows)}
</tbody></table></div>
{extra_html}
<details><summary>Direct library theorems used ({len(used)})</summary>
<div class="table-scroll"><table class="list"><thead><tr><th scope="col">Statement</th><th scope="col">Declaration</th></tr></thead>
<tbody>
{chr(10).join(theorem_rows)}
</tbody></table></div></details>
</section>"""

    classes_meta = {}
    for n in nodes:
        fam, full_decl, desc = CLASS_META.get(n, ("time", "", ""))
        classes_meta[n] = {
            "family": fam,
            "familyLabel": FAMILY_LABELS.get(fam, fam),
            "decl": full_decl,
            "href": exact_links.get(full_decl, ""),
            "desc": desc,
            "coClosed": CO_CLOSED.get(n, ""),
            "complement": COMPLEMENT.get(n, ""),
            "up": [x for x in nodes if x != n and (n, x) in known],
            "down": [x for x in nodes if x != n and (x, n) in known],
            "provedUp": [x for x in nodes if x != n and (n, x) in proved],
            "provedDown": [x for x in nodes if x != n and (x, n) in proved],
            "sepFrom": [x for x in nodes if (x, n) in refuted or (n, x) in refuted],
        }

    tab_data = {
        "id": tab_id,
        "title": title,
        "nodes": nodes,
        "classes": classes_meta,
        "cells": cells_data,
        "counts": counts,
        "hasse": hasse_reduction(nodes, proved, refuted, known, false),
    }
    return section_html, tab_data


def build_search_index(index: dict) -> list[dict]:
    """Emit site-root-relative search entries (`class-inclusions/index.html#...`)."""
    exact_links = load_exact_links(index)
    entries: list[dict] = []
    for tab_id, tab_title, grid, _ in GRID_SPECS:
        for cls, token in grid.items():
            fam, full_decl, desc = CLASS_META.get(cls, ("", "", ""))
            entries.append({
                "title": f"{cls} ({full_decl.rsplit('.', 1)[-1] if full_decl else token})",
                "kind": "complexity-class",
                "subtitle": f"{tab_title} · {desc}",
                "url": (
                    f"class-inclusions/index.html#tab={quote(tab_id, safe='')}"
                    f"&cls={quote(cls, safe='')}"
                ),
                "keywords": " ".join(filter(None, [cls, token, full_decl, FAMILY_LABELS.get(fam, ""), desc])),
            })
    for group, headline, full_decl, scope, source in FRONTIER_HIGHLIGHTS:
        if not exact_links or full_decl in exact_links:
            entries.append({
                "title": headline,
                "kind": "separation",
                "subtitle": f"{group} · {full_decl}",
                "url": "class-inclusions/index.html#tab=algebraic",
                "keywords": f"{headline} {full_decl} {scope} {source}",
            })
    return entries


def _safe_json(obj) -> str:
    return json.dumps(obj, separators=(",", ":")).replace("<", "\\u003c")


STYLE = """.class-inclusions{max-width:1320px}
.zoo-crossnav{display:flex;flex-wrap:wrap;gap:.5em .9em;font-size:.9em;margin:0 0 .8em;padding:.45em .75em;border-radius:8px;background:color-mix(in srgb,var(--code-bg) 55%,var(--body-bg))}
.zoo-crossnav a{text-decoration:none;font-weight:500}
.zoo-crossnav a:hover{text-decoration:underline}
.zoo-toolbar{display:flex;flex-wrap:wrap;gap:.6em;align-items:center;margin:1em 0;padding:.65em .8em;border:1px solid var(--code-bg);border-radius:10px;background:color-mix(in srgb,var(--code-bg) 30%,var(--body-bg))}
.zoo-tabs,.zoo-filters{display:flex;flex-wrap:wrap;gap:.35em}
.zoo-btn{border:1px solid var(--code-bg);background:var(--body-bg);color:inherit;border-radius:7px;padding:.35em .75em;font:inherit;font-size:.88em;cursor:pointer}
.zoo-btn:hover{background:color-mix(in srgb,var(--code-bg) 60%,var(--body-bg))}
.zoo-btn[aria-selected="true"],.zoo-btn[aria-pressed="true"]{font-weight:650;border-color:currentColor;background:color-mix(in srgb,var(--theorem-color) 45%,var(--body-bg))}
.zoo-search{font:inherit;font-size:.88em;padding:.35em .65em;border:1px solid var(--code-bg);border-radius:7px;background:var(--body-bg);color:inherit;min-width:12em;flex:1}
.zoo-panel[hidden]{display:none}
.zoo-panel-head{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:baseline;gap:.6em;margin-top:.6em}
.zoo-panel-head h2{margin:.2em 0}
.zoo-kpis{display:flex;flex-wrap:wrap;gap:.45em;font-size:.85em}
.zoo-kpi{padding:.2em .6em;border-radius:999px;border:1px solid var(--code-bg);background:color-mix(in srgb,var(--code-bg) 35%,var(--body-bg))}
.zoo-note{font-size:.93em;opacity:.92;max-width:95ch}
.zoo-hasse-box{border:1px solid var(--code-bg);border-radius:10px;padding:.65em .8em;margin:.8em 0 1em;background:color-mix(in srgb,var(--code-bg) 18%,var(--body-bg))}
.zoo-hasse-bar{display:flex;flex-wrap:wrap;justify-content:space-between;gap:.5em;font-size:.84em;margin-bottom:.4em}
.zoo-hasse-title{font-weight:600}
.zoo-hasse-legend{display:flex;flex-wrap:wrap;gap:.8em;align-items:center}
.swatch{display:inline-block;width:18px;height:0;vertical-align:middle;margin-right:4px}
.sw-solid{border-top:2.2px solid #1b8a5a}
.sw-dashed{border-top:2.2px dashed #c27d0e}
.sw-sep{border-top:2.5px solid #c93838}
.zoo-hasse-svg{overflow-x:auto}
.zoo-hasse-svg svg{display:block;width:100%;height:auto;min-width:560px}
.zoo-hasse-svg .h-node{cursor:pointer;transition:opacity .12s}
.zoo-hasse-svg .h-edge{cursor:pointer;transition:opacity .12s}
.zoo-hasse-svg.dimmed .h-node:not(.hi){opacity:.22}
.zoo-hasse-svg.dimmed .h-edge:not(.hi){opacity:.12}
.zoo-hasse-svg .h-node.selected rect{stroke-width:2.8}
.zoo-family-bar{display:flex;flex-wrap:wrap;gap:.4em .8em;margin-top:.45em;font-size:.8em}
.zoo-fam-chip{display:inline-flex;align-items:center;gap:5px}
.zoo-fam-dot{width:9px;height:9px;border-radius:3px;display:inline-block}
.zoo-legend{display:flex;flex-wrap:wrap;gap:.35em .6em;margin:.6em 0}
.zoo-legend-item{display:inline-flex;align-items:center;gap:.4em;font-size:.85em;padding:.15em .45em;border-radius:6px;border:1px solid var(--code-bg)}
.zoo-legend-mark{display:inline-block;min-width:2em;text-align:center;padding:.05em .3em;border-radius:4px;font-weight:600}
.table-scroll{overflow-x:auto;margin:.6em 0 1em}
.grid-scroll{overflow:auto;max-height:calc(100vh - var(--header-height,3em) - 5em)}
.class-inclusions table{border-collapse:collapse}
.class-inclusions th,.class-inclusions td{padding:.24em .46em;border:1px solid var(--code-bg);font-size:.88em}
.class-inclusions p,.class-inclusions summary{overflow-wrap:break-word}
.grid-caption{font-style:italic;margin:.2em 0;font-size:.9em}
.class-inclusions .grid{border-collapse:separate;border-spacing:0}
.class-inclusions .grid th,.class-inclusions .grid td{border-width:0 1px 1px 0}
.class-inclusions .grid thead th{border-top-width:1px}
.class-inclusions .grid th:first-child{border-left-width:1px}
.grid td{text-align:center;min-width:2.3em;white-space:nowrap;cursor:pointer}
.grid td.same{cursor:default}
.grid th{white-space:nowrap;background:var(--body-bg);cursor:pointer}
.grid thead th{position:sticky;top:0;z-index:1}
.grid tbody th{position:sticky;left:0;text-align:left}
.grid thead th:first-child{left:0;z-index:2;cursor:default}
.grid a{display:block;color:inherit;text-decoration:none}
.grid td.cell-dim{opacity:.16}
.grid tr.row-hide{display:none}
.grid th.col-hide,.grid td.col-hide{display:none}
.grid th.cone-hi{box-shadow:inset 0 0 0 2px #2a78d6;font-weight:700}
.grid td.cell-selected{outline:2.5px solid currentColor;outline-offset:-2px;font-weight:700}
.proved,.chained{background:var(--theorem-color)}
.refuted{background:var(--axiom-and-constant-color)}
.known{background:color-mix(in srgb,var(--theorem-color) 35%,var(--body-bg))}
.false{background:color-mix(in srgb,var(--axiom-and-constant-color) 35%,var(--body-bg))}
.open{background:color-mix(in srgb,var(--structure-and-inductive-color) 25%,var(--body-bg))}
.list td,.list th{text-align:left;vertical-align:top}
.list td:first-child{white-space:nowrap}
.list code{overflow-wrap:anywhere}
.zoo-highlights{display:grid;grid-template-columns:repeat(auto-fill,minmax(300px,1fr));gap:.75em;margin:.75em 0 1.2em}
.zoo-highlight{border:1px solid var(--code-bg);border-radius:9px;padding:.75em .9em;background:color-mix(in srgb,var(--code-bg) 22%,var(--body-bg))}
.zoo-highlight h3{margin:.15em 0 .25em;font-size:1em}
.zoo-highlight p{margin:.35em 0;font-size:.88em}
.zoo-hl-tag{font-size:.75em;text-transform:uppercase;letter-spacing:.04em;opacity:.75;font-weight:650}
.zoo-hl-decl{font-size:.84em;overflow-wrap:anywhere}
.zoo-hl-src{font-size:.8em;opacity:.82;margin-top:.35em}
.zoo-drawer{position:fixed;right:16px;bottom:16px;width:min(460px,calc(100vw - 32px));max-height:min(74vh,640px);overflow:auto;z-index:40;border:1px solid var(--code-bg);border-radius:12px;padding:.9em 1.05em;background:var(--body-bg);box-shadow:0 8px 30px rgba(0,0,0,.24)}
.zoo-drawer[hidden]{display:none}
.zoo-drawer-head{display:flex;justify-content:space-between;align-items:flex-start;gap:.6em;margin-bottom:.4em}
.zoo-drawer-head h3{margin:0;font-size:1.05em}
.zoo-drawer-close{border:1px solid var(--code-bg);background:transparent;color:inherit;border-radius:6px;padding:.15em .5em;cursor:pointer;font:inherit}
.zoo-steps{margin:.45em 0;padding-left:1.3em;font-size:.88em}
.zoo-steps li{margin:.3em 0}
.zoo-steps code{overflow-wrap:anywhere}
.zoo-badge{display:inline-block;padding:.12em .55em;border-radius:999px;font-size:.8em;font-weight:600;margin-bottom:.35em}
.zoo-sub{font-size:.85em;opacity:.88;margin:.3em 0}
"""

LEGEND = [
    ("proved", "✓", "Direct library theorem"),
    ("proved", "=", "Both inclusions proved"),
    ("chained", "✓*", "Proved by chaining"),
    ("refuted", "✗", "Direct proved non-inclusion"),
    ("refuted", "✗*", "Propagated proved non-inclusion"),
    ("known", "(✓)", "Known in literature (open target)"),
    ("false", "(✗)", "Known false (open target)"),
    ("open", "?", "Open problem in literature"),
]


def render(index: dict) -> str:
    theorems = load_theorems(index)
    exact_links = load_exact_links(index)
    problems: list[str] = []
    sections: list[str] = []
    tabs_payload: list[dict] = []
    for tab_id, title, grid, intro in GRID_SPECS:
        sec_html, tab_data = build_grid(tab_id, title, grid, intro, theorems, exact_links, problems)
        sections.append(sec_html)
        tabs_payload.append(tab_data)
    if problems:
        raise ValueError("inconsistent layers:\n  " + "\n  ".join(problems))

    strict = ", ".join(
        f"<code>{html.escape(f'{a} ⊄ {b}' if relation == 'not_subset' else f'{a} ⊊ {b}')}</code>"
        for a, relation, b, _ in sorted(
            library_facts(UNIFORM, theorems),
            key=lambda f: [list(UNIFORM).index(x) for x in (f[0], f[2])],
        )
        if relation in ("ssubset", "not_subset")
    ) or "none so far"
    legend = "".join(
        f'<span class="zoo-legend-item" title="{html.escape(meaning)}">'
        f'<span class="zoo-legend-mark {css}">{text}</span>{html.escape(meaning)}</span>'
        for css, text, meaning in LEGEND
    )
    tab_buttons = "".join(
        f'<button type="button" class="zoo-btn" role="tab" data-tab-btn="{tid}" '
        f'aria-selected="{"true" if i == 0 else "false"}">{html.escape(title)}</button>'
        for i, (tid, title, _, _) in enumerate(GRID_SPECS)
    )
    sources = "".join(
        f"<tr><td>{html.escape(f'{a} {SYMBOL[relation]} {b}')}</td><td>{inline(source)}</td></tr>"
        for a, relation, b, source in LITERATURE
    )
    co_closed = "".join(
        f"<tr><td>{html.escape(name)}</td><td>{inline(source)}</td></tr>"
        for name, source in CO_CLOSED.items()
    )
    payload = {"tabs": tabs_payload, "familyLabels": FAMILY_LABELS}
    root = "../"
    return f"""<!doctype html>
<html lang="en"><head><meta charset="UTF-8"/><meta name="viewport" content="width=device-width, initial-scale=1"/>
<link rel="stylesheet" href="{root}style.css"/><link rel="icon" href="{root}favicon.svg"/>
<link rel="mask-icon" href="{root}favicon.svg" color="#000000"/>
<title>Complexity Zoo — Inclusions &amp; Separations</title>
<script>const SITE_ROOT="{root}";</script>
<script type="module" src="{root}search.js"></script><script type="module" src="{root}expand-nav.js"></script>
<style>
{STYLE}</style></head>
<body><input id="nav_toggle" type="checkbox"/><header><h1><label for="nav_toggle"></label><span>Documentation</span></h1>
<h2 class="header_filename break_within"><span class="name">Complexity Zoo</span></h2>
<form id="search_form"><input type="text" name="q" autocomplete="off"/>&#32;<button id="search_button" onclick="javascript: form.action='{root}search.html';">Search</button></form></header>
<main class="class-inclusions"><a id="top"></a>
<nav class="zoo-crossnav" aria-label="Site sections">
  <a href="{root}">API docs</a>
  <a href="{root}guide/">Guide</a>
  <a href="{root}viz/results.html">Registered results</a>
</nav>
<h1>Complexity Zoo: inclusions &amp; separations</h1>
<p>Interactive atlas of complexity-class inclusions, equalities and strict separations: what
<code>CslibFrontier</code> proves with direct API links and explicit derivation chains, alongside
unconditional results and open questions from the literature. Rebuilt automatically on every
documentation deployment; the build fails if any proved theorem disagrees with the literature layer.</p>
<div class="zoo-legend">{legend}</div>
<div class="zoo-toolbar" role="region" aria-label="View and filter controls">
  <div class="zoo-tabs" role="tablist" aria-label="Class families">{tab_buttons}</div>
  <div class="zoo-filters" role="group" aria-label="Cell filters">
    <button type="button" class="zoo-btn" data-filter="all" aria-pressed="true">All cells</button>
    <button type="button" class="zoo-btn" data-filter="proved" aria-pressed="false">Proved in library</button>
    <button type="button" class="zoo-btn" data-filter="open-targets" aria-pressed="false">Open targets (✓)/(✗)</button>
    <button type="button" class="zoo-btn" data-filter="separations" aria-pressed="false">Strict separations</button>
    <button type="button" class="zoo-btn" data-filter="open" aria-pressed="false">Open questions ?</button>
  </div>
  <input type="search" class="zoo-search" id="zoo-search" placeholder="Filter classes (e.g. BPP, QMA, Σ₂ᵖ, VP)…" aria-label="Filter classes"/>
</div>
{chr(10).join(sections)}
<details><summary>Model notes, literature axioms ({len(LITERATURE)}) &amp; complement closures ({len(CO_CLOSED)})</summary>
<p>Non-inclusions propagate outward from hierarchy theorems and lower bounds: <code>Z ⊄ Y</code>
implies <code>A ⊄ B</code> whenever <code>Z ⊆ A</code> and <code>B ⊆ Y</code>. In the uniform grid,
the proved strict separations behind <code>✗</code> and <code>✗*</code> ({strict}) hold at the
canonical bit-string encoding <code>encBits</code>; on a subsingleton type every class collapses.
Complements are used in the literature closure for the uniform classes listed below and for the
symmetric pairs <code>NP</code>/<code>coNP</code>, <code>RP</code>/<code>coRP</code>, and
<code>Σ₂ᵖ</code>/<code>Π₂ᵖ</code>.</p>
<div class="table-scroll"><table class="list"><thead><tr><th scope="col">Literature fact</th><th scope="col">Cited source</th></tr></thead>
<tbody>{sources}</tbody></table></div>
<div class="table-scroll"><table class="list"><thead><tr><th scope="col">Class</th><th scope="col">Complement closure reason</th></tr></thead>
<tbody>{co_closed}</tbody></table></div>
</details>
<p class="zoo-note">Unconditional theorems named <code>A_subset_B</code>, <code>A_ssubset_B</code>,
<code>A_eq_B</code> or <code>A_not_subset_B</code> appear automatically.
<a href="https://github.com/cslib-community/cslib-frontier/tree/main/tools/class_inclusions">Generator &amp; literature layer source</a>.</p>
<aside class="zoo-drawer" id="zoo-drawer" hidden aria-live="polite"></aside>
</main>
<nav class="nav"><iframe src="{root}navbar.html" class="navframe" frameBorder="0"></iframe></nav>
<script id="zoo-data" type="application/json">{_safe_json(payload)}</script>
<script src="zoo.js"></script>
</body></html>
"""


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--index", type=Path, required=True,
                        help="doc-gen4 declarations/declaration-data.bmp")
    parser.add_argument("--output", type=Path, default=HERE / "_site",
                        help="directory to write index.html, zoo.js and search-index.json into")
    args = parser.parse_args(argv)
    index = json.loads(args.index.read_text(encoding="utf-8"))
    try:
        page = render(index)
    except ValueError as error:
        print(f"class_inclusions: {error}", file=sys.stderr)
        return 1
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "index.html").write_text(page, encoding="utf-8")
    js_src = HERE / "zoo.js"
    if js_src.exists():
        shutil.copyfile(js_src, args.output / "zoo.js")
    search_entries = build_search_index(index)
    (args.output / "search-index.json").write_text(
        json.dumps(search_entries, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    print(f"wrote {args.output / 'index.html'} ({len(search_entries)} search entries)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
