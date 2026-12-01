# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Build the Algorithms & Data Structures Bound Atlas across execution models and domains."""

from __future__ import annotations

import re
from pathlib import Path

import common

MODELS = [
    "Certified Word RAM",
    "Pure Executable Lean",
    "FreeM Query Model",
    "Streaming Sketch",
    "Property Testing",
    "Distributed Protocol",
    "Abstract / Complexity",
]

DOMAINS = [
    ("graph", "Graphs, DFS & Connectivity"),
    ("shortest-paths", "Shortest Paths"),
    ("mst", "Spanning Trees & Arborescences"),
    ("flow-matching", "Flow, Cuts & Matching"),
    ("sat-pb", "SAT, CSP & Proof Checking"),
    ("sorting-selection", "Sorting, Search & Selection"),
    ("strings", "Strings & Compression"),
    ("algebra-lp", "Linear Algebra, LP & Convex"),
    ("approx-online", "Approximation, Online & FPT"),
    ("dictionaries", "Dictionaries, Hashing & Sketching"),
    ("trees-heaps", "Search Trees, Heaps & Arrays"),
    ("consensus", "Distributed & Consensus"),
    ("testing-query", "Property Testing & Query"),
    ("number-quantum", "Number Theory, Lattice & Quantum"),
]

# Compiled CLI executables declared in `lakefile.toml` and their owning package keys.
CLI_TOOLS: dict[str, dict] = {
    "Algorithms/Lean/CDCL": {
        "exe": "cdcl",
        "cmd": "lake exe cdcl INPUT.cnf [PROOF.lrat]",
        "script": "scripts/Cdcl.lean",
        "desc": "Verified DIMACS CDCL SAT solver with optional LRAT unsat-proof emission",
    },
    "Logics/Propositional/CNF/LRAT": {
        "exe": "lrat_check",
        "cmd": "lake exe lrat_check FORMULA.cnf PROOF.lrat",
        "script": "scripts/LratCheck.lean",
        "desc": "Verified text/binary LRAT (RUP + RAT) unsatisfiability proof checker",
    },
    "Logics/Propositional/PseudoBoolean": {
        "exe": "veripb_elab",
        "cmd": "lake exe veripb_elab FORMULA PROOF",
        "script": "scripts/VeriPBElab.lean",
        "desc": "Verified augmented VeriPB pseudo-Boolean proof elaborator and kernel checker",
    },
    "Logics/Propositional/PseudoBoolean/Graph": {
        "exe": "pb_graph",
        "cmd": "lake exe pb_graph (iso|clique) INPUT [PROOF.pbp]",
        "script": "scripts/PBGraph.lean",
        "desc": "Verified subgraph-isomorphism and maximum-clique certificate checkers",
    },
}

_DOMAIN_RULES: list[tuple[str, tuple[str, ...]]] = [
    ("consensus", ("computability/distributed/",)),
    ("testing-query", ("propertytesting", "/query/", "querycomplexity", "decisiontree")),
    ("sat-pb", ("cdcl", "dpll", "lrat", "veripb", "pseudoboolean", "twosat", "xorsat", "ppsz", "ppz",
                "clause", "csp", "maxtwosat", "sat")),
    ("shortest-paths", ("dijkstra", "bellmanford", "shortestpath", "floyd", "johnson", "apsp")),
    ("mst", ("kruskal", "prim", "boruvka", "minimumspanning", "arborescence", "steinertree")),
    ("flow-matching", ("maxflow", "edmondskarp", "dinic", "pushrelabel", "mincut", "karger",
                       "gomoryhu", "stoerwagner", "matching", "hopcroftkarp", "hungarian",
                       "assignment", "auction", "housingmarket", "maxcut", "maxdicut")),
    ("strings", ("ahocorasick", "kmp", "zfunction", "suffix", "burrowswheeler", "lempelziv",
                 "huffman", "editdistance", "manacher", "palindrome", "cyk", "rope")),
    ("sorting-selection", ("sort", "binarysearch", "select", "median", "deduplicate", "histogram",
                           "threesum", "elementdistinctness", "prefixsum")),
    ("algebra-lp", ("simplex", "ellipsoid", "linearalgebra", "matrix", "strassen", "schonhage",
                    "polynomial", "yates", "freivalds", "submodular", "convex", "dyadic")),
    ("number-quantum", ("aks", "prime", "natgcd", "natsqrt", "natlog", "natclog", "natnthroot",
                        "latticereduction", "lll", "quantum")),
    ("dictionaries", ("countmin", "countsketch", "ams", "misragries", "fkestimator", "distinct",
                      "frequency", "moment", "streaming", "dictionary", "hash", "approximate",
                      "balls", "nearneighbor", "joinsize", "multipass", "graphstream")),
    ("trees-heaps", ("avltree", "btree", "bplustree", "splaytree", "fusiontree", "vanemdeboas",
                     "fenwick", "searchtree", "orderedset", "priorityqueue", "heap", "disjointset",
                     "dynamicarray", "queue", "stack", "optimalbst", "retroactive", "memory",
                     "cellprobe", "packedlane", "statetransition", "oblivious")),
    ("approx-online", ("online", "paging", "kserver", "listupdate", "binpacking", "knapsack",
                       "setcover", "vertexcover", "kcenter", "scheduling", "tsp", "heldkarp",
                       "branchandbound", "iterativecompression", "oddcycle", "pessimistic",
                       "intervaldp", "matroid", "recursion")),
    ("graph", ("dfs", "bfs", "euler", "reachability", "treedecomposition", "triangle", "clique",
               "lubymis", "adjacencylist", "chaincover", "csr", "hamiltonian")),
]

_MAIN_DECL_RE = re.compile(r"`([A-Za-z_][A-Za-z0-9_.₀-₉'?]*)`")
_PUB_THM_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s*)*(?:public\s+)?theorem\s+([A-Za-z_][A-Za-z0-9_.']*)",
    re.MULTILINE,
)


def _package_key(rel: str) -> str:
    """Group a relative path `CslibFrontier/...` into a cohesive algorithm/data-structure package."""
    s = rel.removeprefix("CslibFrontier/").removesuffix(".lean")
    parts = s.split("/")
    if parts[0] == "Algorithms" and len(parts) >= 3 and parts[1] in ("Lean", "WordRAM"):
        if parts[1] == "Lean" and parts[2] == "Query" and len(parts) >= 4:
            return "/".join(parts[:4])
        if parts[2] == "MatrixMultiplication" and len(parts) >= 4:
            return "/".join(parts[:4])
        return "/".join(parts[:3])
    if parts[0] == "DataStructure" and len(parts) >= 3 and parts[1] == "WordRAM":
        return "/".join(parts[:3])
    if parts[0] in ("Algorithms", "DataStructure") and len(parts) >= 2:
        return "/".join(parts[:2])
    if parts[0] == "Computability" and len(parts) >= 3 and parts[1] in (
        "Streaming", "PropertyTesting", "Distributed",
    ):
        return "/".join(parts[:3])
    if s.startswith("Logics/Propositional/CNF/LRAT"):
        return "Logics/Propositional/CNF/LRAT"
    if s.startswith("Logics/Propositional/PseudoBoolean/Graph"):
        return "Logics/Propositional/PseudoBoolean/Graph"
    if s.startswith("Logics/Propositional/PseudoBoolean"):
        return "Logics/Propositional/PseudoBoolean"
    return "/".join(parts[:2])


def _classify_model(pkg: str, sample_imports: str) -> str:
    if pkg.startswith(("Algorithms/WordRAM/", "DataStructure/WordRAM/")):
        return "Certified Word RAM"
    if pkg.startswith("Computability/Streaming/"):
        return "Streaming Sketch"
    if pkg.startswith("Computability/PropertyTesting/"):
        return "Property Testing"
    if pkg.startswith("Computability/Distributed/"):
        return "Distributed Protocol"
    if pkg.startswith("Algorithms/Lean/Query/") or "PFunctor.FreeM" in sample_imports or "FreeM" in sample_imports:
        if "Computability.WordRAM" not in sample_imports:
            return "FreeM Query Model"
    if "Computability.WordRAM" in sample_imports or "DataStructure.Memory" in sample_imports:
        if pkg.startswith(("Algorithms/Lean/", "DataStructure/")):
            return "Pure Executable Lean"
        return "Certified Word RAM"
    if pkg.startswith(("Algorithms/Lean/", "Logics/Propositional/")):
        return "Pure Executable Lean"
    if pkg.startswith("DataStructure/"):
        if any(k in pkg for k in ("CountMin", "ApproximateMembership")):
            return "Streaming Sketch"
        if any(k in pkg for k in ("CellProbe", "Online", "Paging", "KServer", "ListUpdate",
                                  "StateTransition", "Oblivious", "Memory", "HashFamily", "Balls")):
            return "Abstract / Complexity"
        return "Pure Executable Lean"
    return "Abstract / Complexity"


def _classify_domain(pkg: str, title: str) -> str:
    hay = (pkg + " " + title).lower()
    for dom_id, kws in _DOMAIN_RULES:
        if any(k in hay for k in kws):
            return dom_id
    return "graph"


def _human_name(pkg: str) -> str:
    leaf = pkg.rsplit("/", 1)[-1]
    # Keep well-known acronyms intact, insert spaces in CamelCase.
    special = {
        "TwoSAT": "2-SAT", "ThreeSum": "3SUM", "VanEmdeBoas": "van Emde Boas Tree",
        "BPlusTree": "B+ Tree", "BTree": "B-Tree", "AVLTree": "AVL Tree",
        "CountMin": "Count-Min Sketch", "LubyMIS": "Luby MIS", "MaxCut": "Max-Cut",
        "MaxDicut": "Max-Dicut", "MaxFlow": "Max-Flow", "MaxTwoSAT": "Max-2-SAT",
        "FkEstimator": "F_k Moment Estimator", "KServer": "k-Server", "KCenter": "k-Center",
        "OptimalBST": "Optimal BST", "PseudoBoolean": "VeriPB Pseudo-Boolean",
    }
    if leaf in special:
        return special[leaf]
    if leaf.isupper() or leaf in ("CDCL", "DPLL", "LRAT", "CYK", "DFS", "KMP", "TSP", "AKS",
                                  "PPSZ", "PPZ", "CSR", "AMS", "CRDT", "ABD"):
        return leaf
    spaced = re.sub(r"([a-z])([A-Z])", r"\1 \2", leaf)
    spaced = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1 \2", spaced)
    return spaced


def extract(repo: Path, doc_index: common.DocIndex, bib: dict[str, dict],
            guide_links: dict[str, dict]) -> dict:
    """Scan Algorithms, DataStructure, Streaming, PropertyTesting, Distributed & CLI packages."""
    scan_dirs = [
        repo / "CslibFrontier" / "Algorithms",
        repo / "CslibFrontier" / "DataStructure",
        repo / "CslibFrontier" / "Computability" / "Streaming",
        repo / "CslibFrontier" / "Computability" / "PropertyTesting",
        repo / "CslibFrontier" / "Computability" / "Distributed",
        repo / "CslibFrontier" / "Logics" / "Propositional" / "PseudoBoolean",
    ]
    extra_files = sorted((repo / "CslibFrontier" / "Logics" / "Propositional" / "CNF").glob("LRAT*.lean")) \
        if (repo / "CslibFrontier" / "Logics" / "Propositional" / "CNF").is_dir() else []

    all_files: list[Path] = []
    for d in scan_dirs:
        if d.is_dir():
            all_files.extend(sorted(d.rglob("*.lean")))
    all_files.extend(extra_files)

    buckets: dict[str, list[Path]] = {}
    for p in all_files:
        rel = str(p.relative_to(repo))
        buckets.setdefault(_package_key(rel), []).append(p)

    entries: list[dict] = []
    cited_keys_used: set[str] = set()
    total_modules = 0
    total_theorems = 0

    for pkg, paths in sorted(buckets.items()):
        # Choose primary representative file: exact `CslibFrontier/<pkg>.lean`, else `Basic.lean` /
        # `Defs.lean` / `Main.lean` / shortest path.
        exact_root = repo / f"CslibFrontier/{pkg}.lean"
        if exact_root in paths:
            primary = exact_root
        else:
            preferred = [p for p in paths if p.stem in ("Main", "Endpoint", "Correctness", "Security",
                                                        "Complete", "Basic", "Defs", "Elaborate",
                                                        "LRATFile", "Dimacs")]
            primary = preferred[0] if preferred else min(paths, key=lambda p: (len(p.parts), p.name))

        mod_count = len(paths)
        thm_count = 0
        def_count = 0
        cites: list[str] = []
        imports_acc: list[str] = []
        has_wordram_bridge = False
        headlines: list[dict] = []
        guide = None

        prim_rel = str(primary.relative_to(repo))
        prim_txt = primary.read_text(encoding="utf-8", errors="replace")
        title, summary, prim_res = common.parse_module_header(prim_txt)
        main_res: list[tuple[str, str]] = [(b, prim_rel) for b in prim_res]
        texts_by_rel: dict[str, str] = {prim_rel: prim_txt}

        for p in paths:
            rel = str(p.relative_to(repo))
            txt = prim_txt if p == primary else p.read_text(encoding="utf-8", errors="replace")
            texts_by_rel[rel] = txt
            tc, dc = common.count_public_decls(txt)
            thm_count += tc
            def_count += dc
            # Inspect header + imports (first 4 KB) for citations and execution-model markers.
            head_slice = txt[:4500]
            imports_acc.append(head_slice[:1400])
            if "Computability.WordRAM" in head_slice or "/Native/" in rel:
                has_wordram_bridge = True
            for ck in common.extract_citations(head_slice, bib):
                if ck not in cites:
                    cites.append(ck)
            if not guide and guide_links.get(rel):
                guide = guide_links[rel]
            if (not summary or not main_res) and p != primary:
                t2, s2, r2 = common.parse_module_header(txt)
                if not title and t2:
                    title = t2
                if not summary and s2:
                    summary = s2
                if len(main_res) < 4 and r2:
                    main_res.extend((b, rel) for b in r2[: 4 - len(main_res)])

        # Resolve up to 5 headline theorem bullets against their defining module in the package
        # (falling back to public theorems in `primary`).
        seen_hl: set[str] = set()
        for bullet, src_rel in main_res[:6]:
            dm = _MAIN_DECL_RE.search(bullet)
            if not dm:
                continue
            dname = dm.group(1)
            if dname in seen_hl:
                continue
            seen_hl.add(dname)
            desc = re.sub(r"\s+", " ", bullet.split(":", 1)[1]).strip() if ":" in bullet else ""
            if len(desc) > 160:
                desc = desc[:157].rsplit(" ", 1)[0] + "…"
            mod_rel = src_rel
            lno = common.find_decl_line(texts_by_rel[src_rel], dname)
            if lno is None:
                for cand_rel, cand_txt in texts_by_rel.items():
                    if cand_rel == src_rel:
                        continue
                    cand_ln = common.find_decl_line(cand_txt, dname)
                    if cand_ln is not None:
                        mod_rel, lno = cand_rel, cand_ln
                        break
            full_d, api_href = doc_index.resolve(mod_rel, dname)
            headlines.append({
                "decl": full_d,
                "short": dname.rsplit(".", 1)[-1],
                "desc": desc,
                "module": mod_rel,
                "line": lno,
                "apiHref": api_href,
            })
            if len(headlines) >= 5:
                break

        if not headlines:
            for m in _PUB_THM_RE.finditer(prim_txt):
                dname = m.group(1)
                if dname.endswith(("_rfl", "_def", "_apply")) or dname in seen_hl:
                    continue
                seen_hl.add(dname)
                lno = prim_txt.count("\n", 0, m.start(1)) + 1
                full_d, api_href = doc_index.resolve(prim_rel, dname)
                headlines.append({
                    "decl": full_d,
                    "short": dname,
                    "desc": "",
                    "module": prim_rel,
                    "line": lno,
                    "apiHref": api_href,
                })
                if len(headlines) >= 4:
                    break

        imp_blob = "\n".join(imports_acc[:8])
        model = _classify_model(pkg, imp_blob)
        secondary_models: list[str] = []
        if has_wordram_bridge and model != "Certified Word RAM":
            secondary_models.append("Certified Word RAM")
        domain = _classify_domain(pkg, title)
        cli = CLI_TOOLS.get(pkg)
        if cli and not (repo / cli["script"]).is_file():
            cli = None

        cites = cites[:6]
        cited_keys_used.update(cites)
        total_modules += mod_count
        total_theorems += thm_count

        folder = ""
        if mod_count > 1:
            pkg_dir = repo / "CslibFrontier" / pkg
            if pkg_dir.is_dir():
                folder = f"CslibFrontier/{pkg}"
            elif primary.parent.is_dir():
                folder = str(primary.parent.relative_to(repo))

        entries.append({
            "id": pkg,
            "name": _human_name(pkg),
            "title": title or _human_name(pkg),
            "summary": summary,
            "area": pkg.split("/", 1)[0],
            "model": model,
            "alsoModels": secondary_models,
            "domain": domain,
            "primaryModule": prim_rel,
            "folder": folder,
            "apiHref": common.module_api_href(prim_rel),
            "modules": mod_count,
            "theorems": thm_count,
            "defs": def_count,
            "headlines": headlines,
            "citations": cites,
            "cli": cli,
            "guide": guide,
        })

    entries.sort(key=lambda e: (e["cli"] is None, -e["theorems"], e["name"].lower()))
    bib_subset = {k: bib[k] for k in sorted(cited_keys_used) if k in bib}
    model_counts = {
        m: sum(1 for e in entries if e["model"] == m or m in e["alsoModels"])
        for m in MODELS
    }
    domain_counts = {d: sum(1 for e in entries if e["domain"] == d) for d, _ in DOMAINS}

    return {
        "entries": entries,
        "models": MODELS,
        "domains": [{"id": d, "label": lbl, "count": domain_counts[d]} for d, lbl in DOMAINS],
        "modelCounts": model_counts,
        "bib": bib_subset,
        "clis": list(CLI_TOOLS.values()),
        "stats": {
            "packages": len(entries),
            "modules": total_modules,
            "theorems": total_theorems,
            "papers": len(bib_subset),
            "clis": sum(1 for e in entries if e["cli"]),
            "wordRamPackages": sum(
                1 for e in entries
                if e["model"] == "Certified Word RAM" or "Certified Word RAM" in e["alsoModels"]
            ),
        },
    }
