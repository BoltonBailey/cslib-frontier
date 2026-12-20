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
import gzip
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
    "CL": "CL",
    "LogCFL": "LogCFL",
    "SC": "SC",
    "PolyL": "PolyL",
    "P": "P",
    "ZPP": "ZPP",
    "RP": "RP",
    "coRP": "coRP",
    "BPP": "BPP",
    "UP": "UP",
    "FewP": "FewP",
    "NP": "NP",
    "coNP": "coNP",
    "PCP[log,1]": "PCP_log",
    "US": "US",
    "DP": "DP",
    "BH": "BooleanHierarchy",
    "P^NP[log]": "PNPLog",
    "NIPZK": "NIPZK",
    "NISZK": "NISZK",
    "CZK": "CZK",
    "MA": "MA",
    "SBP": "SBP",
    "AM": "AM",
    "O₂ᵖ": "O2P",
    "S₂ᵖ": "S2P",
    "Σ₂ᵖ": "SigmaP_two",
    "Π₂ᵖ": "PiP_two",
    "PH": "PH",
    "SPP": "SPP",
    "LWPP": "LWPP",
    "WPP": "WPP",
    "AWPP": "AWPP",
    "⊕P": "ParityP",
    "C=P": "CeqP",
    "BPP_path": "BPPpath",
    "BQP": "BQP",
    "StoqMA": "StoqMA",
    "QMA": "QMA",
    "A₀PP": "A0PP",
    "PP": "PP",
    "PostBQP": "PostBQP",
    "P^PP": "PWithPPOracle",
    "P^#P": "PWithSharpPOracle",
    "∃ℝ": "ExistsReal",
    "PSPACE": "PSPACE",
    "IP": "IP",
    "NQuasiP": "NQuasiP",
    "E": "E",
    "NE": "NE",
    "EXP": "EXP",
    "MAEXP": "MAEXP",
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

DESCRIPTIVE: dict[str, str] = {
    "FO": "FO",
    "FO(DTC)": "FO_DTC",
    "FO(pos-TC)": "FO_posTC",
    "FO(TC)": "FO_TC",
    "SO-Krom": "SO_Krom",
    "FO(LFP)": "FO_LFP",
    "FO(IFP)": "FO_IFP",
    "SO-Horn": "SO_Horn",
    "SO∃": "SO_E",
    "Π₁¹": "Pi11",
    "Σ₂¹": "Sigma21",
    "Π₂¹": "Pi21",
    "SO": "SO",
    "FO(PFP)": "FO_PFP",
}

# Complexity classes captured by descriptive-complexity nodes on ordered finite structures, shown as
# `= C` badges: label -> (captured class, library characterization or "", cited source). Library
# characterizations are stated for the source-only encoding of ordered structures over a finite
# relational vocabulary (`[L.IsRelational] (v : Vocabulary L)`).
CAPTURES: dict[str, tuple[str, str, str]] = {
    "FO": ("FO-uniform AC⁰", "",
           "Barrington–Immerman–Straubing 1990 (FO[≤, BIT] = DLOGTIME-uniform AC⁰)"),
    "FO(DTC)": ("L", "Cslib.Logic.FO.Ordered.dtcDefinable_iff_encodedLanguage_mem_L", "Immerman 1987"),
    "FO(pos-TC)": ("NL", "Cslib.Logic.FO.Ordered.posTCDefinable_iff_encodedLanguage_mem_NL",
                   "Immerman 1987"),
    "FO(TC)": ("NL", "Cslib.Logic.FO.Ordered.tcDefinable_iff_encodedLanguage_mem_NL",
               "Immerman 1987, 1988"),
    "SO-Krom": ("NL", "Cslib.Logic.FO.Ordered.kromDefinable_iff_encodedLanguage_mem_NL", "Grädel 1992"),
    "FO(LFP)": ("P", "Cslib.Logic.FO.Ordered.lfpDefinable_iff_encodedLanguage_mem_P",
                "Immerman 1986; Vardi 1982"),
    "FO(IFP)": ("P", "", "Gurevich–Shelah 1986 (FO(IFP) = FO(LFP)) with Immerman 1986; Vardi 1982"),
    "SO-Horn": ("P", "Cslib.Logic.FO.Ordered.hornDefinable_iff_encodedLanguage_mem_P", "Grädel 1992"),
    "SO∃": ("NP", "Cslib.Logic.FO.Ordered.esoDefinable_iff_encodedLanguage_mem_NP", "Fagin 1974"),
    "Π₁¹": ("coNP", "Cslib.Logic.SO.Ordered.piOneDefinable_iff_encodedLanguage_mem_PiP",
            "Fagin 1974 (complement); Stockmeyer 1976"),
    "Σ₂¹": ("Σ₂ᵖ", "Cslib.Logic.SO.Ordered.sigmaOneDefinable_iff_encodedLanguage_mem_SigmaP",
            "Stockmeyer 1976"),
    "Π₂¹": ("Π₂ᵖ", "Cslib.Logic.SO.Ordered.piOneDefinable_iff_encodedLanguage_mem_PiP",
            "Stockmeyer 1976"),
    "SO": ("PH", "Cslib.Logic.SO.Ordered.soDefinable_iff_encodedLanguage_mem_PH", "Stockmeyer 1976"),
    "FO(PFP)": ("PSPACE", "Cslib.Logic.FO.Ordered.pfpDefinable_iff_encodedLanguage_mem_PSPACE",
                "Abiteboul–Vianu 1991; Vardi 1982"),
}

# Grids with more than this many classes render a highlighted-class two-list inspector instead of
# a full N x N matrix.
LARGE_GRID_THRESHOLD = 16

# Family metadata for color-coded Hasse diagram nodes and search index subtitles.
CLASS_META: dict[str, tuple[str, str, str]] = {
    # Uniform classes: (family, Lean declaration, concise description)
    "L": ("space", "Cslib.Complexity.L", "Deterministic logarithmic workspace"),
    "SL": ("space", "Cslib.Complexity.SL", "Symmetric logarithmic space (reducible to USTCON)"),
    "RL": ("space", "Cslib.Complexity.RL", "One-sided-error randomized logarithmic space"),
    "BPL": ("space", "Cslib.Complexity.BPL", "Bounded-error randomized logarithmic space"),
    "NL": ("space", "Cslib.Complexity.NL", "Nondeterministic logarithmic workspace"),
    "CL": ("space", "Cslib.Complexity.CL",
           "Catalytic logarithmic space: logspace plus a polynomial full tape that must be restored"),
    "LogCFL": ("space", "Cslib.Complexity.LogCFL", "Languages logspace-reducible to context-free languages (= SAC¹, Venkateswaran 1991)"),
    "SC": ("space", "Cslib.Complexity.SC", "Steve's class: simultaneous polynomial time and polylogarithmic space"),
    "PolyL": ("space", "Cslib.Complexity.PolyL", "Polylogarithmic deterministic workspace ⋃ₖ DSPACE(logᵏ n)"),
    "P": ("time", "Cslib.Complexity.P", "Deterministic polynomial time"),
    "ZPP": ("rand", "Cslib.Complexity.ZPP", "Zero-error probabilistic polynomial time"),
    "RP": ("rand", "Cslib.Complexity.RP", "One-sided-error randomized polynomial time"),
    "coRP": ("rand", "Cslib.Complexity.coRP", "Complements of RP languages"),
    "BPP": ("rand", "Cslib.Complexity.BPP", "Bounded-error probabilistic polynomial time"),
    "UP": ("nondet", "Cslib.Complexity.UP", "Unambiguous nondeterministic polynomial time (≤ 1 witness)"),
    "FewP": ("nondet", "Cslib.Complexity.FewP", "Nondeterministic polynomial time with polynomially many accepting paths"),
    "NP": ("nondet", "Cslib.Complexity.NP", "Nondeterministic polynomial time"),
    "coNP": ("nondet", "Cslib.Complexity.coNP", "Complements of NP languages"),
    "PCP[log,1]": ("nondet", "Cslib.Complexity.PCP",
                   "Probabilistically checkable proofs: O(log n) random bits, O(1) queries"),
    "US": ("nondet", "Cslib.Complexity.US", "Unique-solution polynomial time (exactly one accepting witness)"),
    "DP": ("ph", "Cslib.Complexity.DP", "Difference polynomial time (L₁ \\ L₂ for L₁, L₂ ∈ NP)"),
    "BH": ("ph", "Cslib.Complexity.BooleanHierarchy", "Boolean hierarchy over NP"),
    "P^NP[log]": ("ph", "Cslib.Complexity.PNPLog", "Polynomial time with O(log n) adaptive NP queries (= P^{∥NP})"),
    "NIPZK": ("interactive", "Cslib.Complexity.NIPZK",
              "Noninteractive perfect zero knowledge in the common random string model"),
    "NISZK": ("interactive", "Cslib.Complexity.NISZK",
              "Noninteractive statistical zero knowledge in the common random string model"),
    "CZK": ("interactive", "Cslib.Complexity.CZK", "Computational zero-knowledge interactive proofs"),
    "MA": ("interactive", "Cslib.Complexity.MA", "Merlin–Arthur one-message proofs"),
    "SBP": ("rand", "Cslib.Complexity.SBP", "Small bounded-error probability (exponentially small threshold)"),
    "AM": ("interactive", "Cslib.Complexity.AM", "Arthur–Merlin public-coin proofs"),
    "O₂ᵖ": ("ph", "Cslib.Complexity.O2P", "Oblivious symmetric alternation"),
    "S₂ᵖ": ("ph", "Cslib.Complexity.S2P", "Symmetric alternation (two competing provers)"),
    "Σ₂ᵖ": ("ph", "Cslib.Complexity.SigmaP", "Second existential level Σ₂ᵖ of the polynomial hierarchy"),
    "Π₂ᵖ": ("ph", "Cslib.Complexity.PiP", "Second universal level Π₂ᵖ of the polynomial hierarchy"),
    "PH": ("ph", "Cslib.Complexity.PH", "Polynomial-time hierarchy ⋃ₖ Σₖᵖ"),
    "SPP": ("counting", "Cslib.Complexity.SPP", "Stoic PP: GapP-definable with gap ∈ {0, 1}"),
    "LWPP": ("counting", "Cslib.Complexity.LWPP", "Length-dependent wide PP: GapP-definable with gap ∈ {0, f(|x|)}"),
    "WPP": ("counting", "Cslib.Complexity.WPP", "Wide PP: GapP-definable with gap ∈ {0, f(x)}"),
    "AWPP": ("counting", "Cslib.Complexity.AWPP", "Almost-wide PP (bounded-error gap threshold)"),
    "⊕P": ("counting", "Cslib.Complexity.ParityP", "Parity polynomial time (odd witness count)"),
    "C=P": ("counting", "Cslib.Complexity.CeqP", "Exact-counting polynomial time (GapP value equals zero)"),
    "BPP_path": ("rand", "Cslib.Complexity.BPPpath", "Postselected BPP / bounded-error polynomial time with unequal path lengths"),
    "BQP": ("quantum", "Cslib.Complexity.BQP", "Bounded-error quantum polynomial time"),
    "StoqMA": ("quantum", "Cslib.Complexity.StoqMA", "Stoquastic Merlin–Arthur (classical reversible verifier with |+⟩ ancillas)"),
    "QMA": ("quantum", "Cslib.Complexity.QMA", "Quantum Merlin–Arthur"),
    "A₀PP": ("counting", "Cslib.Complexity.A0PP", "Vyalyi's one-sided gap threshold class containing SBP and QMA"),
    "PP": ("counting", "Cslib.Complexity.PP", "Probabilistic polynomial time (unbounded majority error)"),
    "PostBQP": ("quantum", "Cslib.Complexity.PostBQP", "Postselected bounded-error quantum polynomial time"),
    "P^PP": ("counting", "Cslib.Complexity.PWithPPOracle", "Polynomial time with a PP oracle"),
    "P^#P": ("counting", "Cslib.Complexity.PWithSharpPOracle", "Polynomial time with a #P counting oracle"),
    "∃ℝ": ("nondet", "Cslib.Complexity.ExistsReal", "Existential theory of the reals (polynomial-time reducible to ETR)"),
    "PSPACE": ("high", "Cslib.Complexity.PSPACE", "Deterministic polynomial workspace"),
    "IP": ("interactive", "Cslib.Complexity.IP", "Single-prover interactive proofs"),
    "NQuasiP": ("high", "Cslib.Complexity.NQuasiP", "Nondeterministic quasi-polynomial time NTIME(2^{polylog(n)})"),
    "E": ("high", "Cslib.Complexity.E", "Linear exponential deterministic time DTIME(2^{O(n)})"),
    "NE": ("high", "Cslib.Complexity.NE", "Linear exponential nondeterministic time NTIME(2^{O(n)})"),
    "EXP": ("high", "Cslib.Complexity.EXP", "Deterministic exponential time DTIME(2^{poly(n)})"),
    "MAEXP": ("interactive", "Cslib.Complexity.MAEXP", "Exponential-time Merlin–Arthur proofs"),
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
    # Descriptive complexity on ordered finite structures (Immerman's hierarchy)
    "FO": ("desc-fo", "Cslib.Logic.FO.Ordered.Definable",
           "First-order logic FO[≤, BIT] on ordered finite structures"),
    "FO(DTC)": ("desc-tc", "Cslib.Logic.FO.Ordered.DTCDefinable",
                "First-order logic with deterministic transitive closure (= L on ordered structures)"),
    "FO(pos-TC)": ("desc-tc", "Cslib.Logic.FO.Ordered.PosTCDefinable",
                   "First-order logic with positive transitive closure (= NL on ordered structures)"),
    "FO(TC)": ("desc-tc", "Cslib.Logic.FO.Ordered.TCDefinable",
               "First-order logic with transitive closure (= NL on ordered structures)"),
    "SO-Krom": ("desc-tc", "Cslib.Logic.FO.Ordered.KromDefinable",
                "Existential second-order Krom logic (= NL on ordered structures, Grädel 1992)"),
    "FO(LFP)": ("desc-fp", "Cslib.Logic.FO.Ordered.LFPDefinable",
                "First-order logic with least fixed point (= P on ordered structures, Immerman–Vardi)"),
    "FO(IFP)": ("desc-fp", "Cslib.Logic.FO.IFP.Formula",
                "First-order logic with inflationary fixed point (formula-level; = FO(LFP), Gurevich–Shelah 1986)"),
    "SO-Horn": ("desc-fp", "Cslib.Logic.FO.Ordered.HornDefinable",
                "Existential second-order Horn logic (= P on ordered structures, Grädel 1992)"),
    "SO∃": ("desc-so", "Cslib.Logic.FO.Ordered.ESODefinable",
            "Existential second-order logic Σ₁¹ (= NP, Fagin 1974)"),
    "Π₁¹": ("desc-so", "Cslib.Logic.SO.Ordered.PiOneDefinable",
            "Universal second-order logic Π₁¹ (`PiOneDefinable 1`; = coNP on ordered structures)"),
    "Σ₂¹": ("desc-so", "Cslib.Logic.SO.Ordered.SigmaOneDefinable",
            "Second-order prenex level Σ₂¹ (`SigmaOneDefinable 2`; = Σ₂ᵖ on ordered structures)"),
    "Π₂¹": ("desc-so", "Cslib.Logic.SO.Ordered.PiOneDefinable",
            "Second-order prenex level Π₂¹ (`PiOneDefinable 2`; = Π₂ᵖ on ordered structures)"),
    "SO": ("desc-so", "Cslib.Logic.SO.Ordered.SODefinable",
           "Full second-order logic (= PH, Stockmeyer 1976)"),
    "FO(PFP)": ("desc-high", "Cslib.Logic.FO.Ordered.PFPDefinable",
                "First-order logic with partial fixed point (= PSPACE on ordered structures, Abiteboul–Vianu)"),
}

FAMILY_LABELS: dict[str, str] = {
    "space": "Logspace & Space",
    "time": "Deterministic P",
    "rand": "Randomized",
    "nondet": "Nondet & PCP",
    "interactive": "Interactive & ZK",
    "ph": "Poly Hierarchy",
    "counting": "Counting & Gap",
    "quantum": "Quantum",
    "high": "PSPACE & Exp",
    "circuit": "Boolean Circuits",
    "search": "Total Search",
    "algebraic": "Algebraic Circuits",
    "desc-fo": "First-Order",
    "desc-tc": "Transitive Closure (L / NL)",
    "desc-fp": "Fixed Point / Horn (P)",
    "desc-so": "Second-Order (NP / PH)",
    "desc-high": "Partial Fixed Point (PSPACE)",
}

# Classes equal to their complement, with citation, and symmetric complement pairs.
CO_CLOSED: dict[str, str] = {
    "L": "deterministic; swap accepting and rejecting states",
    "SL": "SL = L (Reingold 2008), which is deterministic",
    "BPL": "the two-sided error bound is symmetric",
    "NL": "Immerman 1988; Szelepcsényi 1987 (NL = coNL)",
    "CL": "deterministic catalytic machine; negate the output bit while restoring the catalyst",
    "LogCFL": "Borodin–Cook–Dymond–Ruzzo–Tompa 1989 (LogCFL = coLogCFL)",
    "SC": "deterministic; swap accepting and rejecting states",
    "PolyL": "deterministic; swap accepting and rejecting states",
    "P": "deterministic; swap accepting and rejecting states",
    "ZPP": "swap the two definite answers",
    "BPP": "the two-sided error bound is symmetric",
    "BH": "Boolean closure of NP is closed under complement by definition",
    "P^NP[log]": "deterministic oracle machine; negate its final output",
    "O₂ᵖ": "symmetric oblivious two-player game; swap the two players",
    "S₂ᵖ": "symmetric two-player game; swap the two provers (Canetti 1996; Russell–Sundaram 1998)",
    "PH": "each level Σₖᵖ has complement Πₖᵖ ⊆ Σₖ₊₁ᵖ",
    "SPP": "subtract the GapP witness function from 1 (Fenner–Fortnow–Kurtz 1994)",
    "LWPP": "subtract the GapP witness function from the length-dependent target (Fenner–Fortnow–Kurtz 1994)",
    "WPP": "subtract the GapP witness function from the polytime target (Fenner–Fortnow–Kurtz 1994)",
    "AWPP": "the two-sided gap threshold is symmetric (Fenner–Fortnow–Kurtz–Li 2003; Fenner 2003)",
    "⊕P": "add one accepting path to flip the witness parity (Papadimitriou–Zachos 1983)",
    "BPP_path": "the two-sided error bound over valid paths is symmetric (Han–Hemaspaandra–Thierauf 1997)",
    "BQP": "the two-sided error bound is symmetric",
    "PP": "Gill 1977, after making the acceptance probability never exactly one half",
    "PostBQP": "PostBQP = PP (Aaronson 2005), or negate the output qubit under identical postselection",
    "P^PP": "deterministic machine with an oracle; negate its final output",
    "P^#P": "deterministic machine with an oracle; negate its final output",
    "PSPACE": "deterministic; swap accepting and rejecting states",
    "IP": "IP = PSPACE (Shamir 1992), which is closed under complement",
    "E": "deterministic; swap accepting and rejecting states",
    "EXP": "deterministic; swap accepting and rejecting states",
    "EXPSPACE": "deterministic; swap accepting and rejecting states",
    # Descriptive complexity on ordered finite structures
    "FO": "closed under negation by definition",
    "FO(DTC)": "FO(DTC) = L on ordered structures (Immerman 1987); also closed under negation",
    "FO(pos-TC)": "FO(pos-TC) = FO(TC) = NL on ordered structures (Immerman 1988; Szelepcsényi 1987)",
    "FO(TC)": "closed under negation by definition (and captures NL = coNL)",
    "SO-Krom": "SO-Krom = NL on ordered structures (Grädel 1992), which is closed under complement",
    "FO(LFP)": "closed under negation on finite structures (Immerman 1986; Vardi 1982)",
    "FO(IFP)": "FO(IFP) = FO(LFP) on finite structures (Gurevich–Shelah 1986)",
    "SO-Horn": "SO-Horn = FO(LFP) = P on ordered structures (Grädel 1992)",
    "SO": "closed under negation by definition (captures PH)",
    "FO(PFP)": "closed under negation on finite structures (Abiteboul–Vianu 1991)",
}
COMPLEMENT: dict[str, str] = {
    "NP": "coNP", "coNP": "NP",
    "RP": "coRP", "coRP": "RP",
    "Σ₂ᵖ": "Π₂ᵖ", "Π₂ᵖ": "Σ₂ᵖ",
    "SO∃": "Π₁¹", "Π₁¹": "SO∃",
    "Σ₂¹": "Π₂¹", "Π₂¹": "Σ₂¹",
}

# Kernel-verified complement-closure theorems: class -> (full Lean theorem name, optional_on_source).
# Non-optional entries are enforced by `--strict-references` and `test_build.py`; optional entries
# activate automatically once their Lean theorem enters the doc-gen4 index. Every entry present in
# the index is used by the *library* complement closure (and linked directly in witness chains and
# the Complement Closure table).
CO_CLOSED_THEOREMS: dict[str, tuple[str, bool]] = {
    "L": ("Cslib.Complexity.compl_mem_L", False),
    "SL": ("Cslib.Complexity.compl_mem_SL", False),
    "BPL": ("Cslib.Complexity.compl_mem_BPL", False),
    "NL": ("Cslib.Complexity.compl_mem_NL", False),
    "CL": ("Cslib.Complexity.compl_mem_CL", False),
    "LogCFL": ("Cslib.Complexity.compl_mem_LogCFL_iff", False),
    "SC": ("Cslib.Complexity.compl_mem_SC", False),
    "PolyL": ("Cslib.Complexity.compl_mem_PolyL", False),
    "P": ("Cslib.Complexity.compl_mem_P", False),
    "ZPP": ("Cslib.Complexity.compl_mem_ZPP", False),
    "BPP": ("Cslib.Complexity.compl_mem_BPP", False),
    "BH": ("Cslib.Complexity.compl_mem_BooleanHierarchy", False),
    "P^NP[log]": ("Cslib.Complexity.compl_mem_PNPLog", False),
    "O₂ᵖ": ("Cslib.Complexity.compl_mem_O2P_iff", False),
    "S₂ᵖ": ("Cslib.Complexity.compl_mem_S2P", False),
    "PH": ("Cslib.Complexity.compl_mem_PH", False),
    "SPP": ("Cslib.Complexity.compl_mem_SPP", False),
    "LWPP": ("Cslib.Complexity.compl_mem_LWPP", False),
    "WPP": ("Cslib.Complexity.compl_mem_WPP", False),
    "AWPP": ("Cslib.Complexity.compl_mem_AWPP", False),
    "⊕P": ("Cslib.Complexity.compl_mem_ParityP", False),
    "BQP": ("Cslib.Complexity.compl_mem_BQP", False),
    "PP": ("Cslib.Complexity.compl_mem_PP", False),
    "PSPACE": ("Cslib.Complexity.compl_mem_PSPACE", False),
    "E": ("Cslib.Complexity.compl_mem_E", False),
    "EXP": ("Cslib.Complexity.compl_mem_EXP", False),
    "EXPSPACE": ("Cslib.Complexity.compl_mem_EXPSPACE", False),
    # Additional complement-closure theorems activated automatically once present in declaration-data.bmp:
    "BPP_path": ("Cslib.Complexity.compl_mem_BPPpath", True),
    "PostBQP": ("Cslib.Complexity.compl_mem_PostBQP", True),
    "P^PP": ("Cslib.Complexity.compl_mem_PWithPPOracle", True),
    "P^#P": ("Cslib.Complexity.compl_mem_PWithSharpPOracle", True),
    "IP": ("Cslib.Complexity.compl_mem_IP", True),
    "FO": ("Cslib.Logic.FO.Ordered.Definable.compl", True),
    "FO(DTC)": ("Cslib.Logic.FO.Ordered.DTCDefinable.compl", True),
    "FO(pos-TC)": ("Cslib.Logic.FO.Ordered.PosTCDefinable.compl", True),
    "FO(TC)": ("Cslib.Logic.FO.Ordered.TCDefinable.compl", True),
    "SO-Krom": ("Cslib.Logic.FO.Ordered.KromDefinable.compl", True),
    "SO-Horn": ("Cslib.Logic.FO.Ordered.HornDefinable.compl", True),
    "SO": ("Cslib.Logic.SO.Ordered.SODefinable.compl", True),
}

# Kernel-verified complement-pair characterizations: `(A, B)` -> tuple of Lean theorems proving
# `Lᶜ ∈ B ↔ L ∈ A` (and dually). All entries are enforced by `--strict-references`.
COMPLEMENT_THEOREMS: dict[tuple[str, str], tuple[str, ...]] = {
    ("NP", "coNP"): ("Cslib.Complexity.mem_coNP",),
    ("coNP", "NP"): ("Cslib.Complexity.mem_coNP",),
    ("RP", "coRP"): ("Cslib.Complexity.mem_coRP",),
    ("coRP", "RP"): ("Cslib.Complexity.mem_coRP",),
    ("Σ₂ᵖ", "Π₂ᵖ"): ("Cslib.Complexity.compl_mem_PiP_iff",),
    ("Π₂ᵖ", "Σ₂ᵖ"): ("Cslib.Complexity.compl_mem_SigmaP_iff",),
    ("SO∃", "Π₁¹"): (
        "Cslib.Logic.SO.Ordered.compl_piOneDefinable_iff_sigmaOneDefinable",
        "Cslib.Logic.SO.Ordered.sigmaOneDefinable_one_iff_eso",
    ),
    ("Π₁¹", "SO∃"): (
        "Cslib.Logic.SO.Ordered.compl_sigmaOneDefinable_iff_piOneDefinable",
        "Cslib.Logic.SO.Ordered.sigmaOneDefinable_one_iff_eso",
    ),
    ("Σ₂¹", "Π₂¹"): ("Cslib.Logic.SO.Ordered.compl_piOneDefinable_iff_sigmaOneDefinable",),
    ("Π₂¹", "Σ₂¹"): ("Cslib.Logic.SO.Ordered.compl_sigmaOneDefinable_iff_piOneDefinable",),
}

# Additional descriptive-complexity entries activated automatically once present in the index
# (without failing `--strict-references` before those theorems land on `main`).
OPTIONAL_EXTRA: list[tuple[str, str, str, str]] = [
    ("FO(IFP)", "eq", "FO(LFP)", "Cslib.Logic.FO.Ordered.ifpDefinable_iff_lfpDefinable"),
]

OPTIONAL_CAPTURES: dict[str, str] = {
    "FO(IFP)": "Cslib.Logic.FO.Ordered.ifpDefinable_iff_encodedLanguage_mem_P",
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
    ("DP", "subset", "Σ₂ᵖ", "DP_subset_SigmaP_two_inter_PiP_two", True),
    ("DP", "subset", "Π₂ᵖ", "DP_subset_SigmaP_two_inter_PiP_two", True),
    ("BH", "subset", "Σ₂ᵖ", "BooleanHierarchy_subset_SigmaP_two_inter_PiP_two", True),
    ("BH", "subset", "Π₂ᵖ", "BooleanHierarchy_subset_SigmaP_two_inter_PiP_two", True),
    ("P^NP[log]", "subset", "Σ₂ᵖ", "PNPLog_subset_SigmaP_two_inter_PiP_two", True),
    ("P^NP[log]", "subset", "Π₂ᵖ", "PNPLog_subset_SigmaP_two_inter_PiP_two", True),
    ("CL", "subset", "NP", "CL_subset_NP_inter_coNP", True),
    ("CL", "subset", "coNP", "CL_subset_NP_inter_coNP", True),
    # Descriptive complexity on ordered finite structures. Theorems taking `(v : Vocabulary L)` hold
    # for finite relational vocabularies `[L.IsRelational]`.
    ("FO", "subset", "FO(DTC)", "Cslib.Logic.FO.Ordered.Definable.dtcDefinable", True),
    ("FO", "subset", "FO(pos-TC)", "Cslib.Logic.FO.Ordered.Definable.posTCDefinable", True),
    ("FO", "subset", "FO(LFP)", "Cslib.Logic.FO.Ordered.Definable.lfpDefinable", True),
    ("FO", "subset", "SO∃", "Cslib.Logic.FO.Ordered.Definable.esoDefinable", True),
    ("FO(DTC)", "subset", "FO(TC)", "Cslib.Logic.FO.Ordered.DTCDefinable.tcDefinable", True),
    ("FO(pos-TC)", "subset", "FO(TC)", "Cslib.Logic.FO.Ordered.PosTCDefinable.tcDefinable", True),
    ("FO(TC)", "eq", "FO(pos-TC)", "Cslib.Logic.FO.Ordered.tcDefinable_iff_posTCDefinable v", True),
    ("SO-Krom", "eq", "FO(TC)", "Cslib.Logic.FO.Ordered.kromDefinable_iff_tcDefinable v", True),
    ("SO-Krom", "subset", "SO-Horn", "Cslib.Logic.FO.Ordered.KromDefinable.hornDefinable v", True),
    ("SO-Krom", "subset", "SO∃", "Cslib.Logic.FO.Ordered.KromDefinable.esoDefinable", True),
    ("SO-Horn", "subset", "FO(LFP)", "Cslib.Logic.FO.Ordered.HornDefinable.lfpDefinable", True),
    ("SO-Horn", "subset", "SO∃", "Cslib.Logic.FO.Ordered.HornDefinable.esoDefinable", True),
    ("FO(IFP)", "subset", "FO(LFP)", "Cslib.Logic.FO.IFP.exists_lfp_iff_ifp", True),
    ("FO(LFP)", "subset", "FO(IFP)", "Cslib.Logic.FO.IFP.realize_lfp_eq_ifp", True),
    ("FO(LFP)", "subset", "FO(PFP)", "Cslib.Logic.FO.Ordered.LFPDefinable.pfpDefinable", True),
    ("Π₁¹", "subset", "Σ₂¹", "Cslib.Logic.SO.Ordered.PiOneDefinable.to_sigmaOneDefinable_succ (k := 1)", True),
    ("Π₁¹", "subset", "Π₂¹", "Cslib.Logic.SO.Ordered.PiOneDefinable.mono (k := 1) (k' := 2)", True),
    ("Σ₂¹", "subset", "SO", "Cslib.Logic.SO.Ordered.SigmaOneDefinable.toSODefinable (k := 2)", True),
    ("Π₂¹", "subset", "SO", "Cslib.Logic.SO.Ordered.PiOneDefinable.toSODefinable (k := 2)", True),
    ("FO(PFP)", "not_subset", "FO(TC)", "Cslib.Logic.FO.Ordered.exists_pfpDefinable_not_tcDefinable", True),
    ("FO(DTC)", "not_subset", "FO", "Cslib.Logic.FO.Ordered.exists_dtcDefinable_not_foDefinable", True),
]

# Multi-theorem instances: (A, relation, B, displayed proof term, declarations). Included when every
# declaration is a theorem in the index; the first declaration is the step's primary link.
COMPOUND_EXTRA: list[tuple[str, str, str, str, tuple[str, ...]]] = [
    ("NP", "subset", "Σ₂ᵖ", "SigmaP_one ▸ SigmaP_subset_SigmaP_succ 1",
     ("SigmaP_subset_SigmaP_succ", "SigmaP_one")),
    ("NP", "subset", "Π₂ᵖ", "SigmaP_one ▸ SigmaP_subset_PiP_succ 1",
     ("SigmaP_subset_PiP_succ", "SigmaP_one")),
    ("coNP", "subset", "Σ₂ᵖ", "PiP_one_eq_coNP ▸ PiP_subset_SigmaP_succ 1",
     ("PiP_subset_SigmaP_succ", "PiP_one_eq_coNP")),
    ("coNP", "subset", "Π₂ᵖ", "PiP_one_eq_coNP ▸ PiP_subset_PiP_succ 1",
     ("PiP_subset_PiP_succ", "PiP_one_eq_coNP")),
    ("P^NP[log]", "subset", "S₂ᵖ",
     "(PNPLog_subset_PWithOracle enc).trans (iUnion_PWithOracle_NP_subset_S2P enc)",
     ("Cslib.Complexity.iUnion_PWithOracle_NP_subset_S2P", "Cslib.Complexity.PNPLog_subset_PWithOracle")),
    ("FO(LFP)", "subset", "SO-Horn",
     "(hornDefinable_iff_encodedLanguage_mem_P v K).2 ∘ (lfpDefinable_iff_encodedLanguage_mem_P v K).1",
     ("Cslib.Logic.FO.Ordered.hornDefinable_iff_encodedLanguage_mem_P", "Cslib.Logic.FO.Ordered.lfpDefinable_iff_encodedLanguage_mem_P")),
    ("SO∃", "subset", "Σ₂¹",
     "SigmaOneDefinable.mono (k := 1) (k' := 2) ∘ sigmaOneDefinable_one_iff_eso.2",
     ("Cslib.Logic.SO.Ordered.SigmaOneDefinable.mono", "Cslib.Logic.SO.Ordered.sigmaOneDefinable_one_iff_eso")),
    ("SO∃", "subset", "Π₂¹",
     "SigmaOneDefinable.to_piOneDefinable_succ (k := 1) ∘ sigmaOneDefinable_one_iff_eso.2",
     ("Cslib.Logic.SO.Ordered.SigmaOneDefinable.to_piOneDefinable_succ", "Cslib.Logic.SO.Ordered.sigmaOneDefinable_one_iff_eso")),
    ("SO", "subset", "FO(PFP)",
     "PFPDefinable.of_encodedLanguage_mem_PSPACE v ∘ PH_subset_PSPACE ∘ SODefinable.encodedLanguage_mem_PH v",
     ("Cslib.Logic.FO.Ordered.PFPDefinable.of_encodedLanguage_mem_PSPACE", "Cslib.Complexity.PH_subset_PSPACE",
      "Cslib.Logic.SO.Ordered.SODefinable.encodedLanguage_mem_PH")),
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
    # Further logspace, polylog-space and catalytic classes
    ("L", "subset", "CL", "by definition (ignore the catalytic tape)"),
    ("NL", "subset", "CL",
     "NL ⊆ TC¹ ⊆ CL (Buhrman–Cleve–Koucký–Loff–Speelman, STOC 2014)"),
    ("BPL", "subset", "CL",
     "BPL ⊆ PL ⊆ TC¹ via integer matrix powering (Allender–Ogihara 1996) and TC¹ ⊆ CL "
     "(Buhrman–Cleve–Koucký–Loff–Speelman, STOC 2014)"),
    ("CL", "subset", "ZPP", "Buhrman–Cleve–Koucký–Loff–Speelman, STOC 2014"),
    ("NL", "subset", "LogCFL", "Sudborough 1978 (J. ACM 25(3))"),
    ("LogCFL", "subset", "P", "Sudborough 1978 (logspace reductions to CFLs, which are in P)"),
    ("LogCFL", "subset", "CL",
     "LogCFL = SAC¹ (Venkateswaran 1991) ⊆ TC¹ ⊆ CL (Buhrman–Cleve–Koucký–Loff–Speelman, STOC 2014)"),
    ("LogCFL", "subset", "PolyL",
     "LogCFL ⊆ DSPACE(log² n) (Lewis–Stearns–Hartmanis 1965; Sudborough 1978)"),
    ("L", "subset", "SC", "by definition"),
    ("BPL", "subset", "SC", "Nisan 1994 (Comput. Complexity 4: RL ⊆ SC; the proof covers BPL)"),
    ("BPL", "subset", "L",
     "[OpenAI2026LogSpace] Exact Derandomization of Logarithmic Space (OpenAI preprint, 2026-09-23, with a "
     "Lean proof in `openai/math`; not peer reviewed), hence `L = RL = BPL`; native formalization tracked "
     "in cslib-frontier #9624"),
    ("SC", "subset", "P", "by definition"),
    ("SC", "subset", "PolyL", "by definition"),
    ("NL", "subset", "PolyL", "NL ⊆ DSPACE(log² n) (Savitch 1970)"),
    ("PolyL", "subset", "PSPACE", "by definition"),
    ("PolyL", "subset", "NQuasiP", "DSPACE(logᵏ n) ⊆ DTIME(2^{O(logᵏ n)}) by counting configurations"),
    ("PolyL", "subset", "E", "DSPACE(logᵏ n) ⊆ DTIME(2^{O(logᵏ n)}) ⊆ DTIME(2^{O(n)})"),
    ("PolyL", "not_subset", "LogCFL",
     "LogCFL ⊆ DSPACE(log² n) ⊊ DSPACE(log³ n) ⊆ PolyL by the space hierarchy theorem "
     "(Stearns–Hartmanis–Lewis 1965)"),
    ("PolyL", "not_subset", "BPL",
     "BPL ⊆ DSPACE(log^{3/2} n) (Saks–Zhou 1999) ⊊ DSPACE(log² n) ⊆ PolyL by the space hierarchy theorem"),
    ("PSPACE", "not_subset", "PolyL", "space hierarchy theorem (Stearns–Hartmanis–Lewis 1965)"),
    # Exponential and quasi-polynomial time
    ("P", "subset", "E", "by definition"),
    ("E", "subset", "EXP", "by definition"),
    ("E", "subset", "NE", "by definition"),
    ("NP", "subset", "NQuasiP", "by definition"),
    ("NQuasiP", "subset", "NE", "NTIME(2^{logᵏ n}) ⊆ NTIME(2^{O(n)})"),
    ("NE", "subset", "NEXP", "by definition"),
    ("E", "not_subset", "P", "deterministic time hierarchy theorem (Hartmanis–Stearns 1965)"),
    ("EXP", "not_subset", "E", "deterministic time hierarchy theorem (Hartmanis–Stearns 1965)"),
    ("NQuasiP", "not_subset", "NP",
     "nondeterministic time hierarchy theorem (Cook 1973; Seiferas–Fischer–Meyer 1978; Žák 1983)"),
    ("NE", "not_subset", "NQuasiP",
     "NQuasiP ⊆ NTIME(2^{n/2}) ⊊ NTIME(2ⁿ) ⊆ NE by the nondeterministic time hierarchy theorem (Žák 1983)"),
    ("E", "not_subset", "PolyL",
     "PolyL ⊆ DTIME(2^{O(logᵏ n)}) ⊆ DTIME(2^{n/2}) ⊊ DTIME(2ⁿ) ⊆ E by the deterministic time hierarchy "
     "theorem (Hartmanis–Stearns 1965)"),
    ("MAEXP", "not_subset", "MA",
     "MAEXP ⊆ MA would give EXP ⊆ MAEXP ⊆ MA ⊆ Σ₂ᵖ ⊆ EXP, so EXP ⊆ MA, and padding gives "
     "EEXP ⊆ MAEXP ⊆ MA ⊆ EXP, contradicting the deterministic time hierarchy theorem"),
    ("NEXP", "not_subset", "NE",
     "nondeterministic time hierarchy theorem (Cook 1973; Seiferas–Fischer–Meyer 1978; Žák 1983)"),
    ("NEXP", "subset", "MAEXP", "by definition (Merlin's message is the witness; Arthur ignores coins)"),
    ("MA", "subset", "MAEXP", "by definition (padding the verifier's polynomial resources)"),
    ("MAEXP", "subset", "EXPSPACE",
     "enumerate Merlin's exponential message and average over Arthur's coins in exponential space"),
    # Boolean hierarchy and bounded NP queries
    ("NP", "subset", "DP", "by definition (intersect with Σ*)"),
    ("coNP", "subset", "DP", "by definition (intersect Σ* with a coNP language)"),
    ("DP", "subset", "BH", "by definition (DP = BH₂, Papadimitriou–Yannakakis 1984)"),
    ("BH", "subset", "P^NP[log]",
     "each level BHₖ ⊆ P^NP[k] (k adaptive queries suffice), so BH ⊆ P^NP[O(1)] ⊆ P^NP[log] "
     "(Köbler–Schöning–Wagner 1987)"),
    ("P", "subset", "P^NP[log]", "by definition"),
    ("P^NP[log]", "subset", "S₂ᵖ", "P^{NP} ⊆ S₂ᵖ (Russell–Sundaram 1998)"),
    ("P^NP[log]", "subset", "PP", "Beigel–Hemachandra–Wechsung 1991"),
    ("P^NP[log]", "subset", "BPP_path", "Han–Hemaspaandra–Thierauf 1997 (SIAM J. Comput. 26(1))"),
    # Unique, few and gap-definable counting classes
    ("UP", "subset", "FewP", "by definition (Allender 1986)"),
    ("FewP", "subset", "NP", "by definition (Allender 1986)"),
    ("FewP", "subset", "SPP",
     "Köbler–Schöning–Torán 1992; Fenner–Fortnow–Kurtz 1994 (J. CSS 48(1))"),
    ("UP", "subset", "US", "by definition (Blass–Gurevich 1982)"),
    ("coNP", "subset", "US", "Blass–Gurevich 1982 (Inform. Control 55)"),
    ("US", "subset", "DP", "Blass–Gurevich 1982 (at least one and not at least two witnesses)"),
    ("US", "subset", "C=P", "exactly one witness: the GapP function #acc − 1 vanishes"),
    ("SPP", "subset", "LWPP", "by definition (Fenner–Fortnow–Kurtz 1994)"),
    ("LWPP", "subset", "WPP", "by definition (Fenner–Fortnow–Kurtz 1994)"),
    ("WPP", "subset", "C=P", "Fenner–Fortnow–Kurtz 1994 (J. CSS 48(1))"),
    ("SPP", "subset", "⊕P", "Fenner–Fortnow–Kurtz 1994 (SPP ⊆ Modₖ P for every k)"),
    ("WPP", "subset", "AWPP",
     "Fenner–Fortnow–Kurtz–Li 2003 (An oracle builder's toolkit, Inform. Comput. 182(2)): scale the gap "
     "by ⌊2^q / f(x)⌋"),
    ("BQP", "subset", "AWPP", "Fortnow–Rogers 1999 (J. CSS 59(2))"),
    ("AWPP", "subset", "PP", "Li 1993; Fenner 2003 (PP-lowness and a simple definition of AWPP)"),
    ("coNP", "subset", "C=P", "Simon 1975; Wagner 1986 (NP ⊆ coC=P)"),
    ("C=P", "subset", "PP", "Simon 1975; Wagner 1986"),
    # Symmetric alternation
    ("P", "subset", "O₂ᵖ", "by definition"),
    ("O₂ᵖ", "subset", "S₂ᵖ", "by definition (Chakaravarthy–Roy 2006)"),
    ("BPP", "subset", "O₂ᵖ",
     "Chakaravarthy–Roy (STACS 2006; Comput. Complexity 20, 2011): after amplification the "
     "Lautemann shifts can be fixed per input length"),
    ("MA", "subset", "S₂ᵖ", "Russell–Sundaram 1998 (Comput. Complexity 7(2))"),
    ("S₂ᵖ", "subset", "Σ₂ᵖ", "Canetti 1996; Russell–Sundaram 1998 (S₂ᵖ ⊆ Σ₂ᵖ ∩ Π₂ᵖ)"),
    ("S₂ᵖ", "subset", "Π₂ᵖ", "Canetti 1996; Russell–Sundaram 1998 (S₂ᵖ ⊆ Σ₂ᵖ ∩ Π₂ᵖ)"),
    # Small-bias, path-counting and quantum Merlin–Arthur variants
    ("MA", "subset", "SBP", "Böhler–Glaßer–Meister 2006 (J. CSS 72(6))"),
    ("SBP", "subset", "AM", "Böhler–Glaßer–Meister 2006 (J. CSS 72(6))"),
    ("SBP", "subset", "BPP_path", "Böhler–Glaßer–Meister 2006 (J. CSS 72(6))"),
    ("MA", "subset", "BPP_path", "Han–Hemaspaandra–Thierauf 1997 (SIAM J. Comput. 26(1))"),
    ("BPP_path", "subset", "PP", "Han–Hemaspaandra–Thierauf 1997 (SIAM J. Comput. 26(1))"),
    ("BPP_path", "subset", "PH",
     "BPP_path ⊆ BPP^NP ⊆ Σ₃ᵖ (Han–Hemaspaandra–Thierauf 1997; Sipser–Gács–Lautemann relativized)"),
    ("MA", "subset", "StoqMA", "Bravyi–Bessen–Terhal 2006 (MA ⊆ StoqMA ⊆ SBP)"),
    ("StoqMA", "subset", "SBP", "Bravyi–Bessen–Terhal 2006 (MA ⊆ StoqMA ⊆ SBP)"),
    ("StoqMA", "subset", "QMA", "by definition (a stoquastic verifier is a quantum verifier)"),
    ("SBP", "subset", "A₀PP",
     "immediate from the definitions (an SBP machine's acceptance count is a GapP function above a "
     "polynomial-time threshold); cf. Kuperberg 2015 (Theory Comput. 11, SBP ⊆ SBQP = A₀PP)"),
    ("QMA", "subset", "A₀PP", "Vyalyi 2003 (ECCC TR03-021)"),
    ("A₀PP", "subset", "PP", "Vyalyi 2003 (ECCC TR03-021)"),
    # Zero knowledge and the existential theory of the reals
    ("BPP", "subset", "CZK", "by definition (the verifier ignores the prover)"),
    ("NISZK", "subset", "CZK",
     "NISZK ⊆ SZK (Goldreich–Sahai–Vadhan 1999) ⊆ CZK (statistical zero knowledge is computational)"),
    ("CZK", "subset", "IP", "by definition"),
    ("NP", "subset", "∃ℝ", "SAT reduces to ETR by encoding each Boolean variable x as x(x − 1) = 0"),
    ("∃ℝ", "subset", "PSPACE", "Canny 1988 (STOC: some algebraic and geometric computations in PSPACE)"),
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
    # Descriptive complexity on ordered finite structures (Immerman 1999, Descriptive Complexity)
    ("FO", "subset", "FO(DTC)", "by definition"),
    ("FO", "subset", "FO(pos-TC)", "by definition"),
    ("FO", "subset", "FO(LFP)", "by definition"),
    ("FO", "subset", "SO∃", "by definition"),
    ("FO(DTC)", "subset", "FO(TC)", "DTC is TC of a first-order definable deterministic edge relation (Immerman 1987)"),
    ("FO(pos-TC)", "subset", "FO(TC)", "by definition"),
    ("FO(TC)", "subset", "FO(pos-TC)",
     "both capture NL on ordered structures (Immerman 1987), using NL = coNL (Immerman 1988; Szelepcsényi 1987)"),
    ("SO-Krom", "eq", "FO(TC)", "both capture NL on ordered structures (Grädel 1992; Immerman 1987)"),
    ("FO(TC)", "subset", "FO(LFP)", "transitive closure is a positive least fixed point (Immerman 1987)"),
    ("SO-Krom", "subset", "SO∃", "by definition"),
    ("SO-Horn", "subset", "SO∃", "by definition"),
    ("SO-Horn", "eq", "FO(LFP)",
     "both capture P on ordered structures (Grädel 1992; Immerman 1986; Vardi 1982)"),
    ("FO(LFP)", "eq", "FO(IFP)", "Gurevich–Shelah 1986 (Ann. Pure Appl. Logic 32)"),
    ("FO(LFP)", "subset", "FO(PFP)", "least fixed points of positive formulas are partial fixed points "
     "(Abiteboul–Vianu 1991)"),
    ("SO∃", "subset", "Σ₂¹", "by definition (vacuous universal block)"),
    ("SO∃", "subset", "Π₂¹", "by definition (vacuous leading universal block)"),
    ("Π₁¹", "subset", "Σ₂¹", "by definition (vacuous leading existential block)"),
    ("Π₁¹", "subset", "Π₂¹", "by definition (vacuous existential block)"),
    ("Σ₂¹", "subset", "SO", "by definition"),
    ("Π₂¹", "subset", "SO", "by definition"),
    ("SO", "subset", "FO(PFP)",
     "SO = PH (Stockmeyer 1976) ⊆ PSPACE = FO(PFP) (Abiteboul–Vianu 1991; Vardi 1982)"),
    ("FO(DTC)", "not_subset", "FO",
     "PARITY of a unary relation is in L = FO(DTC) (Immerman 1987) but not in FO[≤, BIT] = "
     "DLOGTIME-uniform AC⁰ (Barrington–Immerman–Straubing 1990; Furst–Saxe–Sipser 1984; Ajtai 1983)"),
    ("FO(PFP)", "not_subset", "FO(TC)",
     "FO(PFP) = PSPACE (Abiteboul–Vianu 1991) and FO(TC) = NL (Immerman 1987); "
     "NL ⊆ DSPACE(log² n) (Savitch 1970) ⊊ PSPACE by the space hierarchy theorem"),
]

GRID_SPECS = [
    ("uniform", "Uniform classes", UNIFORM,
     "Bit-string languages at `encBits` (most proved inclusion theorems are polymorphic over every "
     "injective encoding `enc : α ↪ List Bool`; hierarchy separations hold at `encBits`). Interactive "
     "`SZK` is not yet defined in `CslibFrontier`; noninteractive `NIPZK` and `NISZK` (CRS model) are included. "
     "Note on provenance: `L = SL = RL = BPL` rests on `BPL ⊆ L` from `[OpenAI2026LogSpace]` (OpenAI preprint, "
     "2026-09-23, with its own Lean proof), which is not peer reviewed and not yet formalized here "
     "(cslib-frontier #9624)."),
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
    ("descriptive", "Descriptive complexity", DESCRIPTIVE,
     "Immerman-style logics as classes of queries on ordered finite structures (`FO.Ordered.Query`: "
     "universe `{0, …, n − 1}` with `n ≥ 2`, the canonical order, `BIT`, and constants), each node "
     "labelled with the complexity class it captures. Badges and several inclusions use the library's "
     "capture theorems for the source-only encoding over finite relational vocabularies "
     "(`[L.IsRelational] (v : Vocabulary L)`). `FO(IFP)` has no separate ordered-query predicate; its "
     "edges are the formula-level Gurevich–Shelah translations on all finite structures. Unordered "
     "structures, where `FO(LFP)` cannot express parity and captures no class, are out of scope."),
]

# Grids whose literature closure uses `CO_CLOSED` and `COMPLEMENT`.
COMPLEMENT_TABS = frozenset({"uniform", "descriptive"})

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
     "Derived from `CountingNativeEndpoint.exists_declaredCounter` on `encProd encUnary encCNF` and "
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
    """Theorem name -> (full name, link relative to this page), from a doc-gen4 index.

    Short names are registered only for top-level class namespaces (`ALLOWED_PARENTS`), so
    dot-notation helpers on predicates such as `IsVNPComplete.VNP_subset_VP` are never mistaken for
    unconditional theorems by the name scan; when several share a short name, the alphabetically
    first full name wins. Every local theorem is also registered under its full name (which contains
    a dot and so never matches the scan) for explicit references in `EXTRA` and `COMPOUND_EXTRA`.
    """
    found: dict[str, tuple[str, str]] = {}
    declarations = index.get("declarations", {})
    for name in sorted(declarations):
        info = declarations[name]
        link = info.get("docLink", "")
        if info.get("kind") != "theorem" or not link.startswith(LOCAL_PREFIXES):
            continue
        entry = (name, "../" + link.removeprefix("./"))
        found[name] = entry
        if _is_top_level_class_theorem(name):
            found.setdefault(name.rsplit(".", 1)[-1], entry)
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
    sep_re = re.compile(r"_(%s)_" % "|".join(re.escape(rel) for rel in RELATIONS))
    facts = []
    for name in sorted(theorems):
        if theorems[name][0] == name:  # full-name entries are for explicit references only
            continue
        match = sep_re.search(name, 1)
        if not match:
            continue
        lhs, rel, rhs = name[:match.start()], match.group(1), name[match.end():]
        if rhs and lhs in label and rhs in label:
            facts.append((label[lhs], rel, label[rhs], name))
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
    for a, relation, b, applied in OPTIONAL_EXTRA:
        if a in grid and b in grid and applied.split()[0] in theorems:
            facts.append((a, relation, b, applied))
    for a, relation, b, display, decls in COMPOUND_EXTRA:
        if a in grid and b in grid and all(d in theorems for d in decls):
            facts.append((a, relation, b, display))
    return facts


# Displayed proof term -> declarations, for multi-theorem `COMPOUND_EXTRA` steps.
COMPOUND_DECLS: dict[str, tuple[str, ...]] = {e[3]: e[4] for e in COMPOUND_EXTRA}


def _co_partner(x: str, co_closed: dict[str, str] | None = None,
                complement_pairs: dict[str, str] | None = None) -> str | None:
    cc = CO_CLOSED if co_closed is None else co_closed
    cp = COMPLEMENT if complement_pairs is None else complement_pairs
    return x if x in cc else cp.get(x)


def _co_reason(x: str, co_closed: dict[str, str] | None = None,
               complement_pairs: dict[str, str] | None = None) -> str:
    cc = CO_CLOSED if co_closed is None else co_closed
    cp = COMPLEMENT if complement_pairs is None else complement_pairs
    if x in cc:
        return f"{x} = co({x}) ({cc[x]})"
    partner = cp.get(x)
    return f"co({x}) = {partner}" if partner else ""


def close_with_witnesses(
    nodes,
    facts,
    complements: bool,
    *,
    co_closed: dict[str, str] | None = None,
    complement_pairs: dict[str, str] | None = None,
    co_theorems: dict[str, tuple[str, ...]] | None = None,
):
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

    def _step_co_decls(a: str, b: str) -> list[str]:
        if not co_theorems:
            return []
        out: list[str] = []
        for cls in (a, b):
            for decl in co_theorems.get(cls, ()):
                if decl not in out:
                    out.append(decl)
        return out

    sub_wit = shortest_paths()
    if complements:
        # Close inclusions under complements and transitivity to a mutual fixed point, so classes
        # proved equal to NP (such as PCP[log,1]) inherit complement consequences cleanly.
        while True:
            added = False
            for (a, b), chain in list(sub_wit.items()):
                if a == b:
                    continue
                ca = _co_partner(a, co_closed, complement_pairs)
                cb = _co_partner(b, co_closed, complement_pairs)
                if ca and cb and ca in node_set and cb in node_set and (ca, cb) not in sub_wit:
                    step = {
                        "kind": "complement",
                        "lhs": ca,
                        "rel": "subset",
                        "rhs": cb,
                        "from_lhs": a,
                        "from_rhs": b,
                        "why": f"{_co_reason(a, co_closed, complement_pairs)}; "
                               f"{_co_reason(b, co_closed, complement_pairs)}",
                        "via": chain if len(chain) > 1 else [],
                        "ref": chain[0]["ref"] if len(chain) == 1 else "",
                    }
                    decls = _step_co_decls(a, b)
                    if decls:
                        step["co_decls"] = decls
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
            # Complement direct/unpropagated separations first, then propagated separations
            # (preserving the full underlying derivation in `non_via` without misattributing `ref`).
            ordered = sorted(
                non_wit.items(),
                key=lambda kv: (len(kv[1]["left"]) + len(kv[1]["right"]), kv[0]),
            )
            for (a, b), wit in ordered:
                ca = _co_partner(a, co_closed, complement_pairs)
                cb = _co_partner(b, co_closed, complement_pairs)
                if ca and cb and ca in node_set and cb in node_set and (ca, cb) not in non_wit:
                    is_direct = not wit["left"] and not wit["right"]
                    step = {
                        "kind": "complement",
                        "lhs": ca,
                        "rel": "not_subset",
                        "rhs": cb,
                        "from_lhs": a,
                        "from_rhs": b,
                        "why": f"{_co_reason(a, co_closed, complement_pairs)}; "
                               f"{_co_reason(b, co_closed, complement_pairs)}",
                        "ref": wit["base"].get("ref", "") if is_direct else "",
                    }
                    if is_direct and wit["base"].get("stated"):
                        step["stated"] = wit["base"]["stated"]
                    if not is_direct:
                        step["non_via"] = wit
                    elif wit["base"].get("non_via"):
                        step["non_via"] = wit["base"]["non_via"]
                    decls = _step_co_decls(a, b)
                    if decls:
                        step["co_decls"] = decls
                    if add_base_non(ca, cb, step):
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
        captured = sorted({CAPTURES[m][0] for m in members if m in CAPTURES})
        clusters.append({
            "id": a,
            "members": members,
            "family": fam,
            "eqProved": all_eq_proved,
            "badge": "= " + " = ".join(captured) if captured else "",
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

    rank = layer_ranks(clusters, covers)
    for c in clusters:
        c["rank"] = rank[c["id"]]

    return {"clusters": clusters, "edges": covers, "separations": min_seps}


def layer_ranks(clusters: list[dict], covers: list[dict]) -> dict[str, int]:
    """Vertical layers for the Hasse diagram (rank 0 = smallest classes at the bottom).

    Every cover edge goes strictly upward, and clusters containing a complement pair (`NP`/`coNP`,
    `Σ₂ᵖ`/`Π₂ᵖ`, ...) share one layer. Each group starts midway between its earliest (longest path
    from below) and latest (longest path from above) feasible layer; violated edges are then repaired
    by pushing upward.
    """
    cids = [c["id"] for c in clusters]
    of: dict[str, str] = {m: c["id"] for c in clusters for m in c["members"]}
    up: dict[str, set[str]] = {u: set() for u in cids}
    for e in covers:
        up[e["from"]].add(e["to"])

    def reachable(u: str, v: str) -> bool:
        seen, stack = {u}, [u]
        while stack:
            for w in up[stack.pop()]:
                if w == v:
                    return True
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        return False

    group: dict[str, frozenset[str]] = {u: frozenset({u}) for u in cids}
    for c in clusters:
        for m in c["members"]:
            partner = of.get(COMPLEMENT.get(m, ""))
            u = c["id"]
            if partner and partner != u and not reachable(u, partner) and not reachable(partner, u):
                merged = group[u] | group[partner]
                for w in merged:
                    group[w] = merged
    groups = list(dict.fromkeys(group[u] for u in cids))

    def settle(out: dict[str, int], pairs: list[tuple[str, str]]) -> dict[str, int]:
        """Raise `out` until every pair `(u, v)` has `out[v] > out[u]` and each group shares a layer."""
        for _ in range(len(cids) + 1):
            changed = False
            for u, v in pairs:
                if out[v] < out[u] + 1:
                    out[v] = out[u] + 1
                    changed = True
            for g in groups:
                top = max(out[u] for u in g)
                for u in g:
                    if out[u] != top:
                        out[u] = top
                        changed = True
            if not changed:
                return out
        raise ValueError("Hasse layering: complement-pair constraints are unsatisfiable")

    upward = [(e["from"], e["to"]) for e in covers]
    earliest = settle({u: 0 for u in cids}, upward)
    height = max(earliest.values(), default=0)
    from_top = settle({u: 0 for u in cids}, [(v, u) for u, v in upward])
    # Place every group midway in its feasible window, so loosely constrained classes such as `E`,
    # `NE` or `PolyL` sit between their neighbours instead of hugging one end, then repair upward.
    rank = {}
    for g in groups:
        lo = max(earliest[u] for u in g)
        hi = min(height - from_top[u] for u in g)
        for u in g:
            rank[u] = (lo + hi) // 2
    settle(rank, upward)
    low = min(rank.values(), default=0)
    return {u: r - low for u, r in rank.items()}


def _decl_tokens(applied: str) -> list[str]:
    """Theorem names behind a step: the primary link first, then any auxiliary declarations."""
    if applied in COMPOUND_DECLS:
        return list(COMPOUND_DECLS[applied])
    return [applied.split()[0]]


def _enrich_lib_step(step: dict, theorems: dict[str, tuple[str, str]]) -> dict:
    ref = step.get("ref", "")
    out: dict = {"lhs": step["lhs"], "rel": SYMBOL.get(step["rel"], step["rel"]), "rhs": step["rhs"]}
    if step.get("kind") == "complement":
        out["kind"] = "complement"
        out["from"] = f"{step['from_lhs']} {out['rel']} {step['from_rhs']}"
        if step.get("via"):
            out["via"] = [_enrich_lib_step(s, theorems) for s in step["via"]]
        if step.get("non_via"):
            out["nonVia"] = _enrich_non(step["non_via"], theorems)
    if step.get("stated"):
        out["stated"] = step["stated"]
    aux: list[dict] = []
    if ref:
        toks = _decl_tokens(ref)
        primary = toks[0]
        if primary in theorems:
            full, href = theorems[primary]
            if ref in COMPOUND_DECLS:
                out["decl"] = ref
                aux.extend({"decl": theorems[t][0], "href": theorems[t][1]}
                           for t in toks[1:] if t in theorems)
            else:
                out["decl"] = full + ref[len(primary):]
            out["href"] = href
    for t in step.get("co_decls", ()):
        if t in theorems:
            entry = {"decl": theorems[t][0], "href": theorems[t][1]}
            if entry not in aux:
                aux.append(entry)
    if aux:
        out["aux"] = aux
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
    if step.get("non_via"):
        out["nonVia"] = _enrich_non(step["non_via"], None)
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
    large = len(nodes) > LARGE_GRID_THRESHOLD  # inspector lists instead of an N × N matrix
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

    lib_co_closed: dict[str, str] = {}
    lib_complement: dict[str, str] = {}
    lib_co_theorems: dict[str, tuple[str, ...]] = {}
    if tab_id in COMPLEMENT_TABS:
        for cls, (decl, _) in CO_CLOSED_THEOREMS.items():
            if cls in grid and decl in theorems:
                lib_co_closed[cls] = CO_CLOSED.get(cls, decl)
                lib_co_theorems[cls] = (decl,)
        for a, b in COMPLEMENT.items():
            decls = COMPLEMENT_THEOREMS.get((a, b), ())
            if a in grid and b in grid and decls and all(d in theorems for d in decls):
                lib_complement[a] = b
                lib_co_theorems[a] = decls

    proved, refuted = close_with_witnesses(
        nodes,
        facts,
        complements=bool(lib_co_closed or lib_complement),
        co_closed=lib_co_closed,
        complement_pairs=lib_complement,
        co_theorems=lib_co_theorems,
    )
    literature = [f for f in LITERATURE if f[0] in grid and f[2] in grid]
    known, false = close_with_witnesses(nodes, literature, complements=tab_id in COMPLEMENT_TABS)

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

        def add(cell_html: str) -> None:
            if not large:
                cells.append(cell_html)

        for b in nodes:
            pair = (a, b)
            key = f"{a}:{b}"
            if (pair in proved and pair not in known) or (pair in refuted and pair not in false):
                problems.append(f"{a} vs {b}: the library proves what the literature layer does not")
            if a == b:
                add(f'<td class="same" data-a="{html.escape(a)}" '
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
                    add(mark("proved", text, f"{a} ⊆ {b}: {direct[pair]} (click for derivation)",
                                      a, b, status, href(direct[pair])))
                else:
                    add(mark("chained", text,
                                      f"{a} ⊆ {b}, in {len(proved[pair])} proved steps (click to inspect)",
                                      a, b, status))
            elif pair in refuted:
                is_dir = pair in direct_non
                text = "✗" if is_dir else "✗*"
                status = "refuted" if is_dir else "refuted_chained"
                counts[status] += 1
                cells_data[key] = {"s": status, "m": text, "non": _enrich_non(refuted[pair], theorems)}
                if is_dir:
                    add(mark("refuted", "✗",
                                      f"{a} ⊄ {b}: {direct_non[pair]} (click for derivation)",
                                      a, b, status, href(direct_non[pair])))
                else:
                    add(mark("refuted chained", "✗*",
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
                add(mark("known", "(✓)",
                                  f"{a} ⊆ {b}: known in literature, open formalization target",
                                  a, b, "known"))
            elif pair in false:
                counts["false"] += 1
                cells_data[key] = {"s": "false", "m": "(✗)", "litNon": _enrich_non(false[pair], None)}
                add(mark("false", "(✗)",
                                  f"{a} ⊄ {b}: known non-inclusion, open formalization target",
                                  a, b, "false"))
            else:
                counts["open"] += 1
                rev_state = ("proved" if (b, a) in proved else
                             "known" if (b, a) in known else
                             "refuted" if (b, a) in refuted else
                             "false" if (b, a) in false else "open")
                cells_data[key] = {"s": "open", "m": "?", "converse": rev_state}
                add(mark("open", "?", f"{a} ⊆ {b}: open problem in complexity theory",
                                  a, b, "open"))
        if not large:
            rows.append(f'<tr data-row="{html.escape(a)}">' + "".join(cells) + "</tr>")

    used = sorted({(a, r, b, d) for a, r, b, d in facts},
                  key=lambda f: (nodes.index(f[0]), nodes.index(f[2]), f[3]))
    theorem_rows = []
    for a, relation, b, declaration in used:
        prim = _decl_tokens(declaration)[0]
        full = theorems[prim][0]
        shown = declaration if declaration in COMPOUND_DECLS else full + declaration[len(prim):]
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

    if large:
        options = "".join(f'<option value="{html.escape(n)}">{html.escape(n)}</option>' for n in nodes)
        matrix_html = f"""<div class="zoo-inspector" id="insp-{tab_id}" data-insp="{tab_id}">
<div class="zoo-insp-head"><label>Class <select class="zoo-insp-select" aria-label="Class to inspect">
<option value="">— choose —</option>{options}</select></label>
<span class="zoo-insp-hint">Hover or click a class in the diagram (or choose one here) to list how it
compares with every other class; click an entry for its theorem or literature derivation. The search
box above narrows these lists and fades non-matching classes in the diagram.</span></div>
<div class="zoo-insp-body"></div>
</div>"""
    else:
        head = ('<tr><th scope="col">⊆</th>'
                + "".join(f'<th scope="col" data-cls="{html.escape(b)}">{html.escape(b)}</th>'
                          for b in nodes) + "</tr>")
        matrix_html = f"""<p class="grid-caption">Row class ⊆ column class — click any cell to inspect its theorem or literature derivation chain.</p>
<div class="table-scroll grid-scroll"><table class="grid" data-grid="{tab_id}">
<thead>{head}</thead>
<tbody>
{chr(10).join(rows)}
</tbody></table></div>"""

    split_open, split_close = ('<div class="zoo-split">', "</div>") if large else ("", "")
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
{split_open}<div class="zoo-hasse-box" data-hasse="{tab_id}">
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
{matrix_html}{split_close}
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
        capture: dict = {}
        if n in CAPTURES:
            cap_cls, cap_decl, cap_src = CAPTURES[n]
            if not cap_decl and n in OPTIONAL_CAPTURES and OPTIONAL_CAPTURES[n] in theorems:
                cap_decl = OPTIONAL_CAPTURES[n]
            capture = {"cls": cap_cls, "decl": cap_decl if cap_decl in exact_links else "",
                       "href": exact_links.get(cap_decl, ""), "source": cap_src}
        co_decl_info = CO_CLOSED_THEOREMS.get(n)
        co_decl = co_decl_info[0] if co_decl_info and co_decl_info[0] in theorems else ""
        classes_meta[n] = {
            "capture": capture,
            "family": fam,
            "familyLabel": FAMILY_LABELS.get(fam, fam),
            "decl": full_decl,
            "href": exact_links.get(full_decl, ""),
            "desc": desc,
            "coClosed": CO_CLOSED.get(n, ""),
            "coClosedDecl": theorems[co_decl][0] if co_decl else "",
            "coClosedHref": theorems[co_decl][1] if co_decl else "",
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
        "large": large,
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
@media screen and (min-width:1001px){:root{--zoo-nav-w:clamp(12em,17vw,18em)}body>nav.nav{left:1ex;width:var(--zoo-nav-w);max-width:none}main.class-inclusions{margin-left:calc(var(--zoo-nav-w) + 2em);margin-right:1.5em;max-width:1320px;width:auto}}
.zoo-crossnav{display:flex;flex-wrap:wrap;gap:.5em .9em;font-size:.9em;margin:0 0 .8em;padding:.45em .75em;border-radius:8px;background:color-mix(in srgb,var(--code-bg) 55%,var(--body-bg))}
html[data-csf-surface="docgen"] .zoo-crossnav{display:none}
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
.zoo-hasse-svg svg{display:block;width:100%;height:auto;margin:0 auto;min-width:560px}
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
.grid-scroll{position:relative;z-index:0;isolation:isolate;overflow:auto;max-height:calc(100vh - var(--header-height,3em) - 5em)}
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
.grid thead th{position:sticky;top:0;z-index:2}
.grid tbody th{position:sticky;left:0;z-index:1;text-align:left}
.grid thead th:first-child{left:0;z-index:3;cursor:default}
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
.zoo-badge-fam{border:1px solid var(--fam-col,var(--code-bg));background:color-mix(in srgb,var(--fam-col,var(--code-bg)) 18%,var(--body-bg))}
.zoo-sub{font-size:.85em;opacity:.88;margin:.3em 0}
.zoo-inspector{border:1px solid var(--code-bg);border-radius:10px;padding:.65em .8em;margin:.8em 0 1em}
.zoo-split{display:grid;grid-template-columns:minmax(0,1fr) minmax(300px,30em);gap:0 1em;align-items:start}
.zoo-split .zoo-inspector{position:sticky;top:calc(var(--header-height,3em) + .5em);max-height:calc(100vh - var(--header-height,3em) - 1.5em);overflow:auto}
@media (max-width:1100px){.zoo-split{grid-template-columns:minmax(0,1fr)}.zoo-split .zoo-inspector{position:static;max-height:none}}
.zoo-insp-head{display:flex;flex-wrap:wrap;align-items:center;gap:.5em 1em;font-size:.88em}
.zoo-insp-select{font:inherit;padding:.25em .5em;border:1px solid var(--code-bg);border-radius:6px;background:var(--body-bg);color:inherit;margin-left:.3em}
.zoo-insp-hint{opacity:.8;flex:1;min-width:16em}
.zoo-insp-cols{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,22em),1fr));gap:.6em 1.4em;margin-top:.6em}
.zoo-insp-cols h4{margin:.2em 0 .35em;font-size:.95em}
.zoo-insp-group{margin:.3em 0 .55em}
.zoo-insp-group[hidden]{display:none}
.zoo-insp-glabel{font-size:.78em;text-transform:uppercase;letter-spacing:.03em;opacity:.75;font-weight:650;margin-bottom:.2em}
.zoo-insp-items{display:flex;flex-wrap:wrap;gap:.3em}
.zoo-insp-item{border:1px solid var(--code-bg);border-radius:6px;padding:.12em .5em;font:inherit;font-size:.85em;color:inherit;cursor:pointer;display:inline-flex;gap:.35em;align-items:center}
.zoo-insp-item[hidden]{display:none}
.zoo-insp-item b{font-weight:700;min-width:1.4em;text-align:center}
.zoo-insp-item.cell-selected{outline:2.5px solid currentColor;outline-offset:-1px}
.zoo-insp-empty{opacity:.7;font-size:.85em;font-style:italic}
.zoo-insp-pick h4{margin:.6em 0 .35em;font-size:.95em}
.zoo-insp-cls{border:1px solid var(--code-bg);border-radius:6px;padding:.12em .5em;font:inherit;font-size:.85em;color:inherit;background:none;cursor:pointer}
.zoo-insp-cls:hover,.zoo-insp-item:hover{border-color:currentColor}
.zoo-insp-cls[hidden]{display:none}
.zoo-hasse-svg .h-node.q-miss{opacity:.22}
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
    co_closed_rows = []
    for name, source in CO_CLOSED.items():
        info = CO_CLOSED_THEOREMS.get(name)
        if info and info[0] in theorems:
            full, link = theorems[info[0]]
            thm_cell = f'<a href="{html.escape(link)}"><code>{html.escape(full)}</code></a>'
        else:
            thm_cell = "<em>literature only</em>"
        co_closed_rows.append(
            f"<tr><td>{html.escape(name)}</td><td>{thm_cell}</td><td>{inline(source)}</td></tr>"
        )
    co_closed = "".join(co_closed_rows)
    pairs = ", ".join(f"<code>{html.escape(a)}</code>/<code>{html.escape(b)}</code>"
                      for a, b in COMPLEMENT.items() if list(COMPLEMENT).index(a) < list(COMPLEMENT).index(b))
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
<div class="zoo-crossnav" role="navigation" aria-label="Site sections">
  <a href="{root}api.html">API docs</a>
  <a href="{root}guide/">Guide</a>
  <a href="{root}viz/results.html">Registered results</a>
</div>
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
  <input type="search" class="zoo-search" id="zoo-search" placeholder="Filter classes (e.g. BPP, QMA, Σ₂ᵖ, VP, FO(LFP))…" aria-label="Filter classes"/>
</div>
{chr(10).join(sections)}
<details><summary>Model notes, literature axioms ({len(LITERATURE)}) &amp; complement closures ({len(CO_CLOSED)})</summary>
<p>Non-inclusions propagate outward from hierarchy theorems and lower bounds: <code>Z ⊄ Y</code>
implies <code>A ⊄ B</code> whenever <code>Z ⊆ A</code> and <code>B ⊆ Y</code>. In the uniform grid,
the proved strict separations behind <code>✗</code> and <code>✗*</code> ({strict}) hold at the
canonical bit-string encoding <code>encBits</code>; on a subsingleton type every class collapses.
Complements are used in the literature closure of the uniform and descriptive grids for the classes
listed below and for the symmetric pairs {pairs}.</p>
<div class="table-scroll"><table class="list"><thead><tr><th scope="col">Literature fact</th><th scope="col">Cited source</th></tr></thead>
<tbody>{sources}</tbody></table></div>
<div class="table-scroll"><table class="list"><thead><tr><th scope="col">Class</th><th scope="col">Verified theorem</th><th scope="col">Complement closure reason</th></tr></thead>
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


def full_name_references() -> list[str]:
    """Fully qualified theorem names the page cites outside the auto-scanned `A_subset_B` names."""
    refs = [e[3].split()[0] for e in EXTRA if e[3].startswith("Cslib.")]
    refs += [d for e in COMPOUND_EXTRA for d in e[4] if d.startswith("Cslib.")]
    refs += [decl for _, decl, _ in CAPTURES.values() if decl]
    refs += [decl for decl, optional in CO_CLOSED_THEOREMS.values() if not optional]
    refs += [d for decls in COMPLEMENT_THEOREMS.values() for d in decls]
    refs += [decl for _, _, decl, _, _ in FRONTIER_HIGHLIGHTS if decl]
    return sorted(set(refs))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--index", type=Path, required=True,
                        help="doc-gen4 declarations/declaration-data.bmp")
    parser.add_argument("--output", type=Path, default=HERE / "_site",
                        help="directory to write index.html, zoo.js and search-index.json into")
    parser.add_argument("--strict-references", action="store_true",
                        help="fail unless every full-name reference is a local theorem in the index "
                             "(for the real doc-gen4 index; synthetic test indexes omit them)")
    args = parser.parse_args(argv)
    with args.index.open("rb") as source:
        if source.peek(2).startswith(b"\x1f\x8b"):
            with gzip.GzipFile(fileobj=source) as expanded:
                index = json.load(expanded)
        else:
            index = json.load(source)
    if args.strict_references:
        # The same lookup the renderer uses: a local theorem with a doc-gen4 link.
        usable = load_theorems(index)
        missing = [name for name in full_name_references() if name not in usable]
        if missing:
            print("class_inclusions: references that are not local theorems in the index: "
                  f"{', '.join(missing)}", file=sys.stderr)
            return 1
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
