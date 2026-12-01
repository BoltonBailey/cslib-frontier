# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Extract complexity problems, completeness theorems, reductions, and `enc_structure` layouts."""

from __future__ import annotations

import re
from pathlib import Path

import common

# Completeness / hardness statement signatures.
_COMPLETE_PATTERNS: list[tuple[re.Pattern[str], str, bool]] = [
    (re.compile(r"\bNPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "NP-complete", True),
    (re.compile(r"\bNPHard\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "NP-hard", False),
    (re.compile(r"\bcoNPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "coNP-complete", True),
    (re.compile(r"\bcoNPHard\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "coNP-hard", False),
    (re.compile(r"\bPSPACEComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "PSPACE-complete", True),
    (re.compile(r"\bPSPACEHard\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "PSPACE-hard", False),
    (re.compile(r"\bNLComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "NL-complete", True),
    (re.compile(r"\bLogSpaceComplete\s+@?NL\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "NL-complete", True),
    (re.compile(r"\bLogSpaceComplete\s+@?SL\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "SL-complete", True),
    (re.compile(r"\bLogSpaceComplete\s+@?L\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "L-complete", True),
    (re.compile(r"\bLogSpaceComplete\s+@?P\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "P-complete", True),
    (re.compile(r"\bPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "P-complete", True),
    (re.compile(r"\bEXPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "EXP-complete", True),
    (re.compile(r"\bNEXPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "NEXP-complete", True),
    (re.compile(r"\bDPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "DP-complete", True),
    (re.compile(r"\bPPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "PP-complete", True),
    (re.compile(r"\bPolyTimeComplete\s+@?ParityP\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "⊕P-complete", True),
    (re.compile(r"\bPolyTimeComplete\s+@?US\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "US-complete", True),
    (re.compile(r"\bPolyTimeComplete\s+@?PSPACE\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "PSPACE-complete", True),
    (re.compile(r"\bSharpPComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "#P-complete (parsimonious)", True),
    (re.compile(r"\bSharpPMetricComplete\s+(\([^)]+\)|\S+)\s+(?:\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "#P-complete (metric)", True),
    (re.compile(r"\bSharpPMetricHard\s+(\([^)]+\)|\S+)\s+(?:\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "#P-hard (metric)", False),
    (re.compile(r"\bCountingTuringComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "#P-complete (Turing)", True),
    (re.compile(r"\bSharpPTuringComplete\s+(\([^)]+\)|\S+)\s+(\([^)]+\)|[A-Za-z0-9_.']+)" ), "#P-complete (Turing)", True),
]
_LEVIN_HARD_RE = re.compile(r"\bLevinHard\s+([A-Za-z0-9_.']+)")

# Explicit binary reduction predicates between concrete named problems.
_ARG = r"(\([^()\n]+\)|[A-Za-z0-9_.']+ᶜ?)"
_REDUCTION_PATTERNS: list[tuple[re.Pattern[str], str]] = [
    (re.compile(rf"\bPolyTimeReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤ₚ (poly-time many-one)"),
    (re.compile(rf"\bLogSpaceReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤ᴸ (log-space many-one)"),
    (re.compile(rf"\bPolyTimeOneOneReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤₁ᵖ (poly-time one-one)"),
    (re.compile(rf"\bLogSpaceOneOneReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤₁ᴸ (log-space one-one)"),
    (re.compile(rf"\bParsimoniousReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤ₚₐᵣ (parsimonious #P)"),
    (re.compile(rf"\bMetricReducible\s+{_ARG}\s+{_ARG}\s+(?:\([^()\n]+\)|\S+)\s+{_ARG}\s+{_ARG}"), "≤ₘₑₜ (metric #P)"),
    (re.compile(rf"\bCountingTuringReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤ᵀ (#P Turing)"),
    (re.compile(rf"\bPolyTimeTuringReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤ᵀᵖ (poly-time Turing)"),
    (re.compile(rf"\bSearchReducible\s+{_ARG}\s+{_ARG}\s+{_ARG}\s+{_ARG}"), "≤ₛ (TFNP search)"),
]
_LEVIN_RED_RE = re.compile(r"\bLevinReduction\s+([A-Za-z0-9_.']+)\s+([A-Za-z0-9_.']+)")
# Reduction call inside proof body: e.g. `ThreeSAT_npHard.mono ...` or `polyTimeReducible_X_Y`.
_PROOF_HARD_CALL_RE = re.compile(r"\b([A-Z][A-Za-z0-9_']*?)_(npHard|coNPHard|pspaceHard|nlHard|pHard|sharpPHard|sharpPMetricHard)\b")
# Start of the next top-level Lean declaration, docstring, attribute, or scope command (column 0).
_NEXT_TOP_LEVEL_RE = re.compile(
    r"\n(?:/--|/-!|@\[|(?:public|private|protected|noncomputable|partial|unsafe|scoped|local)\s+"
    r"|(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|example|axiom|opaque|"
    r"enc_structure|namespace|section|end|open|variable|universe|attribute|set_option|#)\b)"
)

_THM_HEADER_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s*)*(?:public\s+)?(?:noncomputable\s+)?(theorem|def)\s+"
    r"([A-Za-z_][A-Za-z0-9_.']*)((?:(?!:=)[\s\S]){0,420}?):\s*((?:(?!:=|\bwhere\b)[\s\S]){1,360}?)(?::=|\bwhere\b)",
    re.MULTILINE,
)
_ENC_START_RE = re.compile(r"^enc_structure\s+([A-Za-z_][A-Za-z0-9_.']*)", re.MULTILINE)
_STRUCT_DEF_RE = re.compile(
    r"^structure\s+([A-Za-z0-9_']+)[^\n]*\bwhere\b\n((?:(?:[ \t]+.*|)\n)*?)(?=^(?:deriving|end|section|namespace|/--|@|public|private|def|abbrev|theorem|structure|enc_structure|\Z))",
    re.MULTILINE,
)

# Generic bare encoding identifiers that should always carry their enclosing namespace.
_BARE_ENC_NAMES = frozenset({"enc", "encoding"})
# Generic leaf problem names that retain their parent qualifier (`SelfClosingDoor.Reachability`).
_QUALIFIED_PROBLEM_LEAVES = frozenset({
    "Reachability", "Satisfiable", "Acceptance", "Decision", "Evaluation", "Solvable",
})

# Generic type/set variables to exclude when matching concrete named problems.
_GENERIC_VARS = frozenset({
    "A", "B", "C", "D", "L", "L'", "L₁", "L₂", "M", "P", "Q", "R", "S", "T", "X", "Y", "Z",
    "f", "g", "h", "s", "t", "x", "y", "∅", "Set.univ", "compl", "language", "encodedLanguage",
    "yesSet", "noSet", "target", "source", "self", "other", "pad", "padded", "inst",
})


def _strip_outer_parens(s: str) -> str:
    """Strip one pair of outer parentheses only if they match each other around the whole string."""
    s = s.strip()
    if not (s.startswith("(") and s.endswith(")")):
        return s
    depth = 0
    for i, ch in enumerate(s):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0 and i < len(s) - 1:
                return s
    return s[1:-1].strip() if depth == 0 else s


def _split_top_level_header(rest: str) -> tuple[str, str, int] | None:
    """Parse `params : TargetType where` respecting nested `()`, `{}`, `[]`.
    Returns `(params, target_type, end_offset_after_where)` or `None`."""
    depth = 0
    colon_pos: int | None = None
    i = 0
    n = len(rest)
    while i < n:
        ch = rest[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0 and colon_pos is None:
            # Ignore `:=`.
            if i + 1 < n and rest[i + 1] == "=":
                return None
            colon_pos = i
        elif depth == 0 and colon_pos is not None and rest.startswith("where", i):
            before_ok = i == 0 or not (rest[i - 1].isalnum() or rest[i - 1] == "_")
            after_pos = i + 5
            after_ok = after_pos == n or not (rest[after_pos].isalnum() or rest[after_pos] == "_")
            if before_ok and after_ok:
                params = re.sub(r"\s+", " ", rest[:colon_pos]).strip()
                stype = re.sub(r"\s+", " ", rest[colon_pos + 1:i]).strip()
                # Strip optional universe/type annotations or trailing tactic tags like `logspace`.
                stype_toks = stype.split()
                if len(stype_toks) >= 2 and stype_toks[-1] in ("logspace", "polytime"):
                    stype = " ".join(stype_toks[:-1])
                return params, stype, after_pos
        i += 1
    return None


def _parse_balanced_fields(block: str) -> list[tuple[str, str]]:
    """Parse `f₁ : enc₁, f₂ : (encList (encPair a b))` across one or more lines without dropping `)`."""
    # Remove `--` line comments first.
    cleaned_lines = [re.sub(r"--.*$", "", ln) for ln in block.splitlines()]
    src = "\n".join(cleaned_lines)
    items: list[str] = []
    buf: list[str] = []
    depth = 0
    for ch in src:
        if ch in "({[":
            depth += 1
            buf.append(ch)
        elif ch in ")}]":
            depth = max(0, depth - 1)
            buf.append(ch)
        elif (ch == "," or ch == "\n") and depth == 0:
            piece = "".join(buf).strip()
            if piece:
                items.append(piece)
            buf = []
        else:
            buf.append(ch)
    tail = "".join(buf).strip()
    if tail:
        items.append(tail)

    fields: list[tuple[str, str]] = []
    for item in items:
        m = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(.+)$", item, re.DOTALL)
        if m:
            fields.append((m.group(1), _clean_enc(m.group(2))))
    return fields


def _preceding_docstring(text: str, start: int) -> str:
    """Extract an immediately preceding `/-- ... -/` docstring above position `start`, if any."""
    prefix = text[max(0, start - 1200):start].rstrip()
    if not prefix.endswith("-/"):
        return ""
    open_idx = prefix.rfind("/--")
    if open_idx < 0:
        return ""
    # Ensure no intervening declaration sits between `-/` and `start` (already guaranteed by rstrip).
    return re.sub(r"\s+", " ", prefix[open_idx + 3:-2]).strip()


def _parse_enc_structures(text: str, lidx: common.LineIndex) -> list[tuple[int, str, str, str, str, str, list[tuple[str, str]]]]:
    """Return `(line, raw_name, ns, params, struct_type, doc, [(field, enc), ...])` for every `enc_structure`."""
    out = []
    n = len(text)
    for m in _ENC_START_RE.finditer(text):
        ename = m.group(1)
        doc = _preceding_docstring(text, m.start())
        hdr = _split_top_level_header(text[m.end(): min(n, m.end() + 600)])
        if hdr is None:
            continue
        params, stype, rel_after_where = hdr
        pos = m.end() + rel_after_where
        # Collect rest of the `where` line plus any subsequent indented continuation lines.
        nl = text.find("\n", pos)
        if nl < 0:
            nl = n
        first_line = text[pos:nl]
        block_lines: list[str] = []
        if first_line.strip():
            block_lines.append(first_line)
        cur = nl + 1
        while cur < n:
            nxt = text.find("\n", cur)
            if nxt < 0:
                nxt = n
            line = text[cur:nxt]
            if line.startswith((" ", "\t")) and line.strip():
                block_lines.append(line)
                cur = nxt + 1
            elif not line.strip() and not block_lines:
                cur = nxt + 1
            else:
                break
        fields = _parse_balanced_fields("\n".join(block_lines))
        if fields:
            out.append((
                lidx.line_at(m.start()),
                ename,
                lidx.namespace_at(m.start()),
                params,
                stype,
                doc,
                fields,
            ))
    return out


def _clean_problem_token(raw: str, mod_hint: str = "", ns_hint: str = "") -> str | None:
    s = _strip_outer_parens(raw.strip())
    # Strip trailing simple parameter like `KColoring k` -> `KColoring`, `KSAT 3` -> `KSAT(3)`.
    parts = s.split()
    if len(parts) == 2 and re.fullmatch(r"\d+", parts[1]):
        head = parts[0]
        suffix = f"({parts[1]})"
    elif len(parts) == 2 and re.fullmatch(r"[a-zκδϵε0-9_']+", parts[1]):
        head = parts[0]
        suffix = ""
    elif len(parts) == 1:
        head = parts[0]
        suffix = ""
    else:
        return None
    comp = ""
    if head.endswith("ᶜ"):
        comp = "ᶜ"
        head = head[:-1]
    if head.endswith(".npRelation"):
        head = head[: -len(".npRelation")]
    if head in ("npRelation", "relation", "problem", "lang") and mod_hint:
        head = mod_hint
    if "." in head:
        segs = head.split(".")
        if segs[-1] in ("language", "set", "problem", "decision"):
            head = segs[-2]
        elif segs[-1] in _QUALIFIED_PROBLEM_LEAVES and len(segs) >= 2 and segs[-2][0].isupper():
            head = f"{segs[-2]}.{segs[-1]}"
        else:
            head = segs[-1]
    elif head in _QUALIFIED_PROBLEM_LEAVES:
        # Recover domain qualifier from active namespace or module hint (`SelfClosingDoor.Reachability`).
        ns_segs = [x for x in ns_hint.split(".") if x and x not in ("Cslib", "Complexity", "Problems")]
        qual = ns_segs[-1] if ns_segs and ns_segs[-1][0].isupper() else mod_hint
        if qual and qual != head:
            head = f"{qual}.{head}"
    if not head or head in _GENERIC_VARS or len(head) < 2:
        return None
    if not (head[0].isupper() or head.startswith(("co", "zeroOne", "int", "bipartite", "sharp"))):
        return None
    if any(ch in head for ch in ("(", ")", "{", "}", "↦", "→", "⁻¹", "[", "]")):
        return None
    return head + suffix + comp


def _clean_enc(raw: str) -> str:
    return _strip_outer_parens(re.sub(r"\s+", " ", raw.strip()))


def _module_problem_hint(rel: str) -> str:
    parts = rel.removesuffix(".lean").split("/")
    if "Problems" in parts:
        idx = parts.index("Problems")
        if idx + 1 < len(parts):
            name = parts[idx + 1]
            if name not in ("Graph", "UGraph"):
                return name
    return ""


def _parse_struct_field_types(text: str) -> dict[str, dict[str, tuple[str, str]]]:
    """Return `{StructName: {field: (lean_type, field_doc)}}` within one file."""
    out: dict[str, dict[str, tuple[str, str]]] = {}
    for m in _STRUCT_DEF_RE.finditer(text):
        sname, body = m.group(1), m.group(2)
        fields: dict[str, tuple[str, str]] = {}
        doc_buf = ""
        for raw in body.splitlines():
            s = raw.strip()
            if s.startswith("deriving "):
                break
            dm = re.match(r"^/--\s*(.*?)\s*-/$", s)
            if dm:
                doc_buf = dm.group(1)
                continue
            if s.startswith("/--"):
                doc_buf = s[3:].strip()
                continue
            if doc_buf and "-/" in s and ":" not in s.split("-/", 1)[-1]:
                doc_buf += " " + s.split("-/", 1)[0].strip()
                continue
            fm = re.match(r"^([a-zA-Z_][a-zA-Z0-9_']*)\s*:\s*(.+)$", s)
            if fm and fm.group(1) != "deriving":
                ftype = fm.group(2).split(":=")[0].strip()
                fields[fm.group(1)] = (ftype, doc_buf)
                doc_buf = ""
        if fields:
            out[sname] = fields
    return out


def extract(repo: Path, doc_index: common.DocIndex, bib: dict[str, dict],
            guide_links: dict[str, dict]) -> dict:
    """Scan `CslibFrontier/Computability/{Complexity,PCP,MCSP}` for reductions & encodings."""
    roots = [
        repo / "CslibFrontier" / "Computability" / "Complexity",
        repo / "CslibFrontier" / "Computability" / "PCP",
        repo / "CslibFrontier" / "Computability" / "MCSP",
    ]
    encodings: list[dict] = []
    enc_by_name: dict[str, dict] = {}
    problems: dict[str, dict] = {}
    edges: list[dict] = []
    seen_edges: set[tuple[str, str, str, str]] = set()
    # Track explicit proof-level reductions when a file proves `B_npHard` from `A_npHard` without a
    # standalone `polyTimeReducible_A_B` theorem.
    inferred_candidates: list[tuple[str, str, str, str, int, str]] = []

    def _module_rank(name: str, rel: str) -> int:
        base = name.rstrip("ᶜ").split("(", 1)[0]
        short = base.rsplit(".", 1)[-1]
        parent = base.split(".", 1)[0] if "." in base else base
        if rel.endswith(f"/Problems/{parent}.lean") or rel.endswith(f"/Problems/{short}.lean"):
            return 0
        if f"/Problems/{parent}/" in rel:
            return 1
        if name == "SAT" and "/CookLevin/" in rel:
            return 1
        if "/Problems/" in rel:
            return 2
        return 3

    def _qualify_enc_name(raw_name: str, ns: str, rel: str) -> str:
        ns_tail = [x for x in ns.split(".")
                   if x and x not in ("Cslib", "Complexity", "Turing", "MultiTapeTM", "Encoding")]
        if raw_name in _BARE_ENC_NAMES:
            if ns_tail:
                return f"{'.'.join(ns_tail[-2:])}.{raw_name}"
            stem = Path(rel).stem
            return f"{stem}.{raw_name}"
        return raw_name

    def ensure_problem(name: str, rel: str, title: str, summary: str, enc: str = "") -> dict:
        p = problems.get(name)
        if p is None:
            guide = guide_links.get(rel)
            p = {
                "id": name,
                "module": rel,
                "apiHref": common.module_api_href(rel),
                "title": title or name,
                "summary": summary,
                "encoding": enc,
                "classes": [],
                "completeness": [],
                "levinHard": False,
                "guide": guide,
                "_rank": _module_rank(name, rel),
            }
            problems[name] = p
        else:
            new_rank = _module_rank(name, rel)
            if new_rank < p["_rank"]:
                p["_rank"] = new_rank
                p["module"] = rel
                p["apiHref"] = common.module_api_href(rel)
                if title:
                    p["title"] = title
                if summary:
                    p["summary"] = summary
            if enc and (not p["encoding"] or (new_rank == 0 and p["encoding"] in _BARE_ENC_NAMES)):
                p["encoding"] = enc
            if not p["guide"] and guide_links.get(rel):
                p["guide"] = guide_links[rel]
        return p

    for root in roots:
        if not root.is_dir():
            continue
        for path in sorted(root.rglob("*.lean")):
            rel = str(path.relative_to(repo))
            text = path.read_text(encoding="utf-8", errors="replace")
            mod_title, mod_summary, _ = common.parse_module_header(text)
            hint = _module_problem_hint(rel)
            has_enc = "enc_structure " in text
            has_comp = any(k in text for k in (
                "Complete", "Hard", "Reducible", "LevinReduction",
            ))
            if not has_enc and not has_comp:
                continue

            lidx = common.LineIndex(text, track_namespaces=True)

            # 1. Extract `enc_structure` records and field layouts (single-line, multiline, parameterized).
            if has_enc:
                struct_fields = _parse_struct_field_types(text)
                for line_no, raw_ename, ns, eparams, stype, edoc, raw_fields in _parse_enc_structures(text, lidx):
                    base_struct = stype.split()[0].rsplit(".", 1)[-1]
                    sfields = struct_fields.get(base_struct, {})
                    fields = []
                    for i, (fname, fenc) in enumerate(raw_fields):
                        ftype, fdoc = sfields.get(fname, ("", ""))
                        fields.append({
                            "name": fname,
                            "enc": fenc,
                            "type": ftype,
                            "doc": fdoc,
                            "framed": i < len(raw_fields) - 1,
                        })
                    qname = _qualify_enc_name(raw_ename, ns, rel)
                    _, api_href = doc_index.resolve(rel, qname if "." in qname else raw_ename)
                    encodings.append({
                        "name": qname,
                        "rawName": raw_ename,
                        "ns": ns,
                        "params": eparams,
                        "struct": stype,
                        "doc": edoc,
                        "fields": fields,
                        "module": rel,
                        "line": line_no,
                        "apiHref": api_href,
                    })

            if not has_comp:
                continue

            for tm in _THM_HEADER_RE.finditer(text):
                # Skip private declarations.
                line_start = text.rfind("\n", 0, tm.start()) + 1
                if "private " in text[line_start:tm.start() + 20]:
                    continue
                dkind, dname, dparams, dtype = tm.groups()
                dtype_flat = re.sub(r"\s+", " ", dtype).strip()
                # Skip conditional implications (`→` in conclusion or reduction hypothesis in params).
                if " → " in dtype_flat or " ↔ " in dtype_flat:
                    continue
                if any(k in dparams for k in ("Hard", "Complete", "Reducible", "Reduction", "⊆")):
                    continue
                lno = lidx.line_at(tm.start(2))
                ns = lidx.namespace_at(tm.start())

                def _qualify_sig_enc(e: str) -> str:
                    ec = _clean_enc(e)
                    return _qualify_enc_name(ec, ns, rel) if ec in _BARE_ENC_NAMES else ec

                # 2a. Completeness / hardness theorems.
                for pat, cls_label, is_complete in _COMPLETE_PATTERNS:
                    cm = pat.search(dtype_flat)
                    if not cm:
                        continue
                    enc_s = _qualify_sig_enc(cm.group(1))
                    prob = _clean_problem_token(cm.group(2), hint, ns)
                    if not prob:
                        continue
                    p = ensure_problem(prob, rel, mod_title, mod_summary, enc_s)
                    if cls_label not in p["classes"]:
                        # Replace `X-hard` if `X-complete` arrives.
                        if is_complete:
                            base_cls = cls_label.split("-complete")[0]
                            p["classes"] = [c for c in p["classes"] if c != f"{base_cls}-hard"]
                        else:
                            base_cls = cls_label.split("-hard")[0]
                            if any(c.startswith(f"{base_cls}-complete") for c in p["classes"]):
                                break
                        p["classes"].append(cls_label)
                    full_d, api_href = doc_index.resolve(rel, dname)
                    p["completeness"].append({
                        "kind": cls_label,
                        "decl": full_d,
                        "short": dname,
                        "encoding": enc_s,
                        "module": rel,
                        "line": lno,
                        "apiHref": api_href,
                    })
                    # Inspect the immediately following proof snippet (≤ 420 chars), bounded at the
                    # start of the next top-level declaration so adjacent theorems cannot leak in.
                    if not is_complete:
                        proof_snip = text[tm.end(): tm.end() + 420]
                        stop = _NEXT_TOP_LEVEL_RE.search(proof_snip)
                        if stop:
                            proof_snip = proof_snip[:stop.start()]
                        for pm in _PROOF_HARD_CALL_RE.finditer(proof_snip):
                            src_prob = pm.group(1)
                            if src_prob != prob and src_prob not in _GENERIC_VARS:
                                inferred_candidates.append(
                                    (src_prob, prob, dname, rel, lno, enc_s)
                                )
                    break

                # 2b. LevinHard certificates.
                lm = _LEVIN_HARD_RE.search(dtype_flat)
                if lm:
                    prob = _clean_problem_token(lm.group(1), hint, ns)
                    if prob:
                        p = ensure_problem(prob, rel, mod_title, mod_summary)
                        p["levinHard"] = True
                        if "Levin-hard (FNP)" not in p["classes"]:
                            p["classes"].append("Levin-hard (FNP)")
                        full_d, api_href = doc_index.resolve(rel, dname)
                        p["completeness"].append({
                            "kind": "Levin-hard (FNP)",
                            "decl": full_d,
                            "short": dname,
                            "encoding": p["encoding"],
                            "module": rel,
                            "line": lno,
                            "apiHref": api_href,
                        })

                # 2c. Explicit problem-to-problem reduction theorems.
                for rpat, rkind in _REDUCTION_PATTERNS:
                    rm = rpat.search(dtype_flat)
                    if not rm:
                        continue
                    enc_a, enc_b, raw_a, raw_b = rm.groups()
                    pa = _clean_problem_token(raw_a, hint, ns)
                    pb = _clean_problem_token(raw_b, hint, ns)
                    if not pa or not pb or pa == pb:
                        continue
                    key = (pa, pb, rkind, dname)
                    if key in seen_edges:
                        break
                    seen_edges.add(key)
                    qa, qb = _qualify_sig_enc(enc_a), _qualify_sig_enc(enc_b)
                    ensure_problem(pa, rel, "", "", qa)
                    ensure_problem(pb, rel, mod_title, mod_summary, qb)
                    full_d, api_href = doc_index.resolve(rel, dname)
                    edges.append({
                        "from": pa,
                        "to": pb,
                        "kind": rkind,
                        "decl": full_d,
                        "short": dname,
                        "encFrom": qa,
                        "encTo": qb,
                        "module": rel,
                        "line": lno,
                        "apiHref": api_href,
                        "explicit": True,
                    })
                    break

                # 2d. Explicit Levin search reductions.
                lrm = _LEVIN_RED_RE.search(dtype_flat)
                if lrm:
                    pa = _clean_problem_token(lrm.group(1), hint, ns)
                    pb = _clean_problem_token(lrm.group(2), hint, ns)
                    if pa and pb and pa != pb:
                        rkind = "≤_Levin (witness-preserving)"
                        key = (pa, pb, rkind, dname)
                        if key not in seen_edges:
                            seen_edges.add(key)
                            ensure_problem(pa, rel, "", "")
                            ensure_problem(pb, rel, mod_title, mod_summary)
                            full_d, api_href = doc_index.resolve(rel, dname)
                            edges.append({
                                "from": pa,
                                "to": pb,
                                "kind": rkind,
                                "decl": full_d,
                                "short": dname,
                                "encFrom": problems[pa]["encoding"],
                                "encTo": problems[pb]["encoding"],
                                "module": rel,
                                "line": lno,
                                "apiHref": api_href,
                                "explicit": True,
                            })

    # Add hardness-chain reductions (clearly marked `via hardness proof`) when no explicit edge
    # already connects `(src, dst)` — this captures classic Karp steps written as
    # `theorem Partition_npHard := SubsetSum_npHard.of_polyTimeReducible ...`.
    direct_pairs = {(e["from"], e["to"]) for e in edges}
    for src, dst, dname, rel, lno, enc_to in inferred_candidates:
        if src not in problems or dst not in problems or (src, dst) in direct_pairs:
            continue
        direct_pairs.add((src, dst))
        full_d, api_href = doc_index.resolve(rel, dname)
        edges.append({
            "from": src,
            "to": dst,
            "kind": "≤ₚ (in hardness proof)",
            "decl": full_d,
            "short": dname,
            "encFrom": problems[src]["encoding"],
            "encTo": enc_to or problems[dst]["encoding"],
            "module": rel,
            "line": lno,
            "apiHref": api_href,
            "explicit": False,
        })

    # Disambiguate any duplicate `enc_structure` names (e.g. two submodules both defining `encItem`)
    # using their enclosing namespace or module stem, and clean internal fields.
    name_freq: dict[str, int] = {}
    for rec in encodings:
        name_freq[rec["name"]] = name_freq.get(rec["name"], 0) + 1
    enc_aliases: dict[str, str] = {}
    for rec in encodings:
        raw_n = rec.pop("rawName")
        ns = rec.pop("ns")
        if name_freq[rec["name"]] > 1:
            ns_tail = [x for x in ns.split(".")
                       if x and x not in ("Cslib", "Complexity", "Turing", "MultiTapeTM")]
            stem = Path(rec["module"]).stem
            qual = ns_tail[-1] if ns_tail and ns_tail[-1] != raw_n else stem
            cand = f"{qual}.{raw_n}"
            if cand in enc_by_name:
                rel_mod = rec["module"].removeprefix("CslibFrontier/Computability/Complexity/").removesuffix(".lean")
                cand = f"{rel_mod.replace('/', '.')}.{raw_n}"
            rec["name"] = cand
        enc_by_name[rec["name"]] = rec
        # Allow `QUADEQ.encoding` or unique short `encCliqueInstance` to link straight to `rec`.
        if ns:
            last_ns = ns.rsplit(".", 1)[-1]
            enc_aliases.setdefault(f"{last_ns}.{raw_n}", rec["name"])
        if name_freq.get(raw_n, 0) == 1:
            enc_aliases.setdefault(raw_n, rec["name"])

    # Attach canonical `Problems/SAT.lean` or `CookLevin/Completeness.lean` metadata onto `SAT`.
    for sat_rel in (
        "CslibFrontier/Computability/Complexity/Problems/SAT.lean",
        "CslibFrontier/Computability/Complexity/CookLevin/Completeness.lean",
    ):
        if (repo / sat_rel).is_file() and "SAT" in problems:
            stxt = (repo / sat_rel).read_text(encoding="utf-8", errors="replace")
            ct, cs, _ = common.parse_module_header(stxt)
            if sat_rel.endswith("/Problems/SAT.lean") or problems["SAT"]["_rank"] > 1:
                problems["SAT"]["module"] = sat_rel
                problems["SAT"]["apiHref"] = common.module_api_href(sat_rel)
                problems["SAT"]["_rank"] = 0
                if ct:
                    problems["SAT"]["title"] = ct
                if cs:
                    problems["SAT"]["summary"] = cs
            if not problems["SAT"]["guide"] and guide_links.get(sat_rel):
                problems["SAT"]["guide"] = guide_links[sat_rel]

    # Attach matching `enc_structure` record name onto each problem and strip internal fields.
    for p in problems.values():
        p.pop("_rank", None)
        enc_tok = p["encoding"].split()[0] if p["encoding"] else ""
        if enc_tok in enc_by_name:
            p["encStruct"] = enc_tok
        elif enc_tok in enc_aliases:
            p["encStruct"] = enc_aliases[enc_tok]
        else:
            p["encStruct"] = ""
        # Deduplicate completeness records by `(kind, short)`.
        dedup = []
        seen_c = set()
        for c in p["completeness"]:
            ck = (c["kind"], c["short"])
            if ck not in seen_c:
                seen_c.add(ck)
                dedup.append(c)
        p["completeness"] = dedup

    # Keep problems that either have a completeness/hardness theorem or participate in a reduction.
    connected = {e["from"] for e in edges} | {e["to"] for e in edges}
    problem_list = sorted(
        (p for p in problems.values() if p["completeness"] or p["id"] in connected),
        key=lambda p: (-(sum(1 for e in edges if e["from"] == p["id"] or e["to"] == p["id"])),
                       p["id"].lower()),
    )
    edges.sort(key=lambda e: (e["from"].lower(), e["to"].lower(), e["kind"]))
    encodings.sort(key=lambda r: r["name"].lower())

    return {
        "problems": problem_list,
        "edges": edges,
        "encodings": encodings,
        "stats": {
            "problems": len(problem_list),
            "completeProblems": sum(1 for p in problem_list if p["completeness"]),
            "edges": len(edges),
            "explicitEdges": sum(1 for e in edges if e["explicit"]),
            "encodings": len(encodings),
            "guideCovered": sum(1 for p in problem_list if p["guide"]),
        },
    }
