#!/usr/bin/env python3
# Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Christian Reitwiessner, Samuel Schlesinger
"""Collect named results, normalize topics and review provenance, and validate declaration links.

Authored entries come from the checked Lean registry, never a separately authored JSON file.
This checks references, not mathematical correspondence or completeness of coverage.
Agent source checks are never classified as `human_reviewed` (`AGENTS.md`, Review cycle).
`--compiled` uses the same Lean output reader as the tidy/declaration audits.
"""
from __future__ import annotations

import argparse
import bisect
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import quote

import check_hygiene
import lean_outputs

ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = "https://github.com/cslib-community/cslib-frontier/blob/main/"
API = "https://www.cslib.io/cslib-frontier/"

REVIEW_STATUSES = (
    "recorded",
    "agent_reviewed",
    "external_agent_reviewed",
    "human_reviewed",
)

REVIEW_LABELS = {
    "recorded": "recorded (unverified against primary source)",
    "agent_reviewed": "agent-reviewed (0 human reviews)",
    "external_agent_reviewed": "outside-fleet agent-reviewed (0 human reviews)",
    "human_reviewed": "human-reviewed",
}

LEAN_REVIEW_MAP = {
    "recorded": "recorded",
    ".recorded": "recorded",
    "agentReviewed": "agent_reviewed",
    ".agentReviewed": "agent_reviewed",
    "externalAgentReviewed": "external_agent_reviewed",
    ".externalAgentReviewed": "external_agent_reviewed",
    "humanReviewed": "human_reviewed",
    ".humanReviewed": "human_reviewed",
}

# Fixed presentation order for top-level areas in `--topics` and `--markdown`.
AREA_ORDER = (
    "complexity",
    "cryptography",
    "algorithms",
    "logic, automata and computability",
    "game theory and economics",
    "combinatorics, probability and analysis",
    "quantum and nonlocal games",
    "learning and statistics",
    "distributed computing",
    "uncategorized",
)

# Canonical topic -> (top-level area, tuple of accepted freeform topic spellings).
# Every freeform topic string in `CslibFrontierResults/` maps to a canonical topic and area.
CANONICAL_TOPICS: dict[str, tuple[str, tuple[str, ...]]] = {
    # complexity
    "structural complexity": (
        "complexity",
        (
            "structural complexity",
            "complexity classes",
            "complexity theory",
            "computational complexity",
            "promise problems",
            "relativization",
        ),
    ),
    "time complexity": ("complexity", ("time complexity",)),
    "space complexity": ("complexity", ("space complexity",)),
    "NP-completeness": ("complexity", ("NP-completeness",)),
    "counting complexity": ("complexity", ("counting complexity", "counting classes")),
    "randomized complexity": (
        "complexity",
        ("randomized complexity", "randomized verification"),
    ),
    "pseudorandomness and derandomization": (
        "complexity",
        ("pseudorandomness and derandomization", "pseudorandomness", "derandomization"),
    ),
    "interactive proofs": ("complexity", ("interactive proofs",)),
    "hardness of approximation": (
        "complexity",
        ("hardness of approximation", "approximation complexity"),
    ),
    "circuit complexity": ("complexity", ("circuit complexity",)),
    "algebraic complexity": ("complexity", ("algebraic complexity",)),
    "communication complexity": ("complexity", ("communication complexity",)),
    "query complexity": ("complexity", ("query complexity",)),
    "fine-grained complexity": ("complexity", ("fine-grained complexity",)),
    "parameterized complexity": ("complexity", ("parameterized complexity",)),
    "average-case complexity": ("complexity", ("average-case complexity",)),
    "meta-complexity": ("complexity", ("meta-complexity",)),
    "Kolmogorov complexity": ("complexity", ("Kolmogorov complexity",)),
    "search problems": ("complexity", ("search problems",)),
    # cryptography
    "cryptography": ("cryptography", ("cryptography",)),
    "differential privacy": ("cryptography", ("differential privacy",)),
    # algorithms
    "algorithms": ("algorithms", ("algorithms",)),
    "graph algorithms": ("algorithms", ("graph algorithms",)),
    "string algorithms": ("algorithms", ("string algorithms",)),
    "comparison algorithms": (
        "algorithms",
        ("comparison algorithms", "comparison selection"),
    ),
    "SAT and exponential algorithms": (
        "algorithms",
        ("SAT and exponential algorithms", "SAT algorithms", "exact exponential algorithms"),
    ),
    "approximation algorithms": ("algorithms", ("approximation algorithms",)),
    "combinatorial optimization": ("algorithms", ("combinatorial optimization",)),
    "randomized algorithms": ("algorithms", ("randomized algorithms",)),
    "property testing": ("algorithms", ("property testing",)),
    "data structures": ("algorithms", ("data structures",)),
    # logic, automata and computability
    "descriptive complexity": (
        "logic, automata and computability",
        ("descriptive complexity",),
    ),
    "proof complexity": ("logic, automata and computability", ("proof complexity",)),
    "propositional logic": (
        "logic, automata and computability",
        ("propositional logic",),
    ),
    "automata theory": ("logic, automata and computability", ("automata theory",)),
    "computability": ("logic, automata and computability", ("computability",)),
    # game theory and economics
    "game theory": ("game theory and economics", ("game theory",)),
    "algorithmic game theory": (
        "game theory and economics",
        ("algorithmic game theory",),
    ),
    "mechanism design": (
        "game theory and economics",
        ("mechanism design", "algorithmic mechanism design"),
    ),
    "cooperative game theory": (
        "game theory and economics",
        ("cooperative game theory",),
    ),
    # combinatorics, probability and analysis
    "analysis of Boolean functions": (
        "combinatorics, probability and analysis",
        ("analysis of Boolean functions",),
    ),
    "coding theory": ("combinatorics, probability and analysis", ("coding theory", "codes")),
    "combinatorics": (
        "combinatorics, probability and analysis",
        ("combinatorics", "combinatorics on words", "extremal combinatorics"),
    ),
    "probability": ("combinatorics, probability and analysis", ("probability",)),
    "matrix analysis": ("combinatorics, probability and analysis", ("matrix analysis",)),
    # quantum and nonlocal games
    "quantum complexity": ("quantum and nonlocal games", ("quantum complexity",)),
    "quantum information": ("quantum and nonlocal games", ("quantum information",)),
    "nonlocal games": ("quantum and nonlocal games", ("nonlocal games",)),
    # learning and statistics
    "online learning": ("learning and statistics", ("online learning",)),
    "statistical learning": ("learning and statistics", ("statistical learning",)),
    # distributed computing
    "distributed computing": ("distributed computing", ("distributed computing",)),
}


def _build_topic_map() -> dict[str, tuple[str, str]]:
    mapping: dict[str, tuple[str, str]] = {}
    for canonical, (area, aliases) in CANONICAL_TOPICS.items():
        if area not in AREA_ORDER:
            raise AssertionError(f"Unknown area {area!r} for {canonical!r}")
        for alias in aliases:
            key = " ".join(alias.split()).lower()
            if key in mapping:
                raise AssertionError(f"Duplicate topic alias: {alias!r}")
            mapping[key] = (canonical, area)
    return mapping


TOPIC_MAP = _build_topic_map()

MODULE_RE = re.compile(r"CslibFrontier(?:\.[A-Za-z_][A-Za-z0-9_]*)+")
REGISTRY_FILE_RE = re.compile(r"CslibFrontierResults(?:/[A-Za-z0-9_]+)+\.lean")
REGISTER_CMD_RE = re.compile(r'^[ \t]*register_result\s+"([^"]+)"\s+where\b', re.M)
_MASKED_REGISTER_CMD_RE = re.compile(r'^[ \t]*register_result\s+"[^"]*"\s+where\b', re.M)
_REGISTER_PREFIX_RE = re.compile(r"[ \t]*register_result\s+")
_REGISTER_WHERE_RE = re.compile(r"\s+where\b")
_IMPORT_RE = re.compile(
    r"^[ \t]*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(CslibFrontier\.[A-Za-z0-9_.]+)",
    re.M,
)

_LEGACY_CHECK_CLAUSE_RE = re.compile(
    r"(?:^|[.;]\s*)("
    r"Outside(?:-fleet)?(?:\s+(?:agent|six-point|scan))*\s+source\s+checks?[^.:]*:\s*.+"
    r"|Independent(?:\s+(?:outside-fleet|agent))*\s+source\s+(?:check|review)s?[^.:]*:\s*.+"
    r"|(?:Non-author\s+)?source\s+checks?\s*:\s*.+"
    r")",
    re.I,
)
_INLINE_OUTSIDE_CHECK_RE = re.compile(
    r"\((outside(?:-fleet)?\s+(?:agent\s+)?source\s+check\s+on\s+PR\s+#\d+[^)]*)\)",
    re.I,
)
_PENDING_CHECK_RE = re.compile(
    r"\b(?:awaits?|awaiting|pending|not\s+yet|todo|tbd|unverified)\b",
    re.I,
)
_AGENT_NOTE_RE = re.compile(
    r"(?:"
    r"\b(?:outside-fleet\s+agent|non-author\s+agent|independent\s+agent)\b"
    r"|\bagent[\s-]+(?:review(?:ed|er|s)?|check(?:ed|s)?|source\s+checks?|audit(?:ed|s)?)\b"
    r"|\bai\s+(?:agent|review(?:er|s)?|check(?:s)?|audit(?:s)?)\b"
    r"|\breviewer-(?:agy|jetski|claude|gemini|codex)\b"
    r"|\b(?:codex|jetski|claude|gemini)[_-][a-z0-9_-]+"
    r")",
    re.I,
)
_UNVERIFIED_LOCATOR_RE = re.compile(r"\b(?:unverified|not\s+verified)\b", re.I)

# Pre-existing reviewed `register_result` entries (explicit `review` != `.recorded` or legacy
# `Source check:` prose in `scope`) whose `sources` still carry `unverified` theorem/locator
# markers or `(pagination unverified)` caveats (#12173). New reviewed entries must verify every
# entry in `sources` (keep paywalled/unverified historical credit in `scope` or `reviewNote`);
# fixing a legacy entry needs no edit here to pass validation (this allowlist may only shrink).
LEGACY_UNVERIFIED_REVIEWED_IDS = frozenset({
    "allender-koucky-word-problem-amplification",
    "almost-entropic-cone-convex",
    "almost-entropic-cone-non-polyhedral",
    "alternation-atime-dspace",
    "babai-szemeredi-reachability",
    "black-white-pebbling-pyramid-klawe",
    "bonet-galesi-ordering-principle-resolution-separation",
    "depth-three-symmetric-separation",
    "gold-informant-identifiable",
    "gold-superfinite-not-identifiable",
    "his-sparse-np-e-ne",
    "jockusch-soare-low-basis",
    "lokam-matrix-rigidity-upper-bound",
    "lokam-random-matrix-rigidity-finite-field",
    "markov-brothers-higher-derivative",
    "markov-duffin-schaeffer-higher-derivative",
    "markov-inversion-complexity",
    "mcsp-ac0-lower-bound",
    "monotone-nc-hierarchy",
    "monotone-nc-hierarchy-in-p",
    "naor-shamir-k-of-k-visual-crypto",
    "naor-shamir-two-of-n-visual-crypto",
    "non-shannon-infinite-families",
    "paterson-zwick-weighted-twig-shrinkage",
    "patrascu-demaine-partial-sums-lower-bound",
    "reed-muller-agreement-boosting-lipton",
    "smolensky-all-prime-majority-correlation",
    "smolensky-all-prime-rank-natural-property",
    "stalmarck-ordering-principle-resolution-upper-bound",
    "subspace-rank-group-entropy",
})


def resolve_topic(topic: str) -> tuple[str, str, bool]:
    """Return `(canonical_topic, area, is_mapped)` for a freeform topic string."""
    cleaned = " ".join(topic.split())
    hit = TOPIC_MAP.get(cleaned.lower())
    if hit is not None:
        return hit[0], hit[1], True
    return cleaned, "uncategorized", False


def unmapped_topics(entries: list[dict]) -> dict[str, list[str]]:
    """Freeform topic strings absent from `CANONICAL_TOPICS`, mapped to example entry IDs."""
    missing: dict[str, list[str]] = defaultdict(list)
    for entry in entries:
        raw = " ".join(entry["topic"].split())
        if not resolve_topic(raw)[2]:
            missing[raw].append(entry["id"])
    return dict(sorted(missing.items()))


def infer_review(entry: dict) -> tuple[str, str]:
    """Determine `(effective_review_status, review_note)` without ever upgrading an agent check
    to `human_reviewed`.

    Explicit non-`recorded` tiers set on `register_result` take precedence. For legacy entries
    left at `recorded`, completed `Source check:` / `Outside-fleet source check:` clauses in
    `scope` are classified as `external_agent_reviewed` or `agent_reviewed`, never
    `human_reviewed`; pending/awaiting wording stays `recorded`.
    """
    declared = entry.get("source_review") or "recorded"
    explicit_note = (entry.get("review_note") or "").strip()
    if declared != "recorded":
        return declared, explicit_note
    normalized = " ".join((entry.get("scope") or "").split())
    match = _LEGACY_CHECK_CLAUSE_RE.search(normalized)
    if match:
        clause = match.group(1).strip()
        head, _, body = clause.partition(":")
        body = body.strip()
        if body and not _PENDING_CHECK_RE.search(head) and not re.match(
            r"^(?:none|pending|awaits?|awaiting|tbd|todo)\b", body, re.I
        ):
            lower = clause.lower()
            tier = (
                "external_agent_reviewed"
                if ("outside-fleet" in lower or lower.startswith("outside "))
                else "agent_reviewed"
            )
            return tier, explicit_note or clause
    inline = _INLINE_OUTSIDE_CHECK_RE.search(normalized)
    if inline:
        clause = inline.group(1).strip()
        if not _PENDING_CHECK_RE.search(clause):
            return "external_agent_reviewed", explicit_note or clause
    return "recorded", explicit_note


def _source_locator_verified(ref: dict) -> bool:
    """Whether one cited source records a non-`unverified` theorem identifier and locator."""
    thm = ref.get("source_theorem")
    loc = ref.get("locator")
    if not thm or not loc:
        return False
    return not (_UNVERIFIED_LOCATOR_RE.search(thm) or _UNVERIFIED_LOCATOR_RE.search(loc))


def locators_verified(entry: dict) -> bool:
    """Whether every cited source records a non-`unverified` theorem identifier and locator."""
    return all(_source_locator_verified(ref) for ref in entry.get("sources", []))


def registry_source_files(root: Path = ROOT) -> list[Path]:
    """Authored Lean registry files under `CslibFrontierResults/`."""
    base = root / "CslibFrontierResults"
    if not base.is_dir():
        return []
    files: list[Path] = []
    legacy = base / "Entries.lean"
    if legacy.is_file():
        files.append(legacy)
    entries_dir = base / "Entries"
    if entries_dir.is_dir():
        files.extend(sorted(entries_dir.rglob("*.lean")))
    return files


def _newline_offsets(text: str) -> list[int]:
    """Sorted 0-based offsets of every `\\n` in `text`, for `O(log n)` line-number lookups."""
    offsets: list[int] = []
    pos = text.find("\n")
    while pos != -1:
        offsets.append(pos)
        pos = text.find("\n", pos + 1)
    return offsets


def _line_number(newline_offsets: list[int], pos: int) -> int:
    """1-based line number of 0-based character offset `pos` given `_newline_offsets(text)`."""
    return bisect.bisect_left(newline_offsets, pos) + 1


def resolve_registry_locations(root: Path = ROOT) -> dict[str, tuple[str, int]]:
    """Map each result slug declared under `CslibFrontierResults/` to `(rel_path, line)`."""
    locations: dict[str, tuple[str, int]] = {}
    for path in registry_source_files(root):
        rel = path.relative_to(root).as_posix()
        text = path.read_text(encoding="utf-8")
        masked = mask_comments_and_strings(text)
        newlines = _newline_offsets(text)
        for match in _MASKED_REGISTER_CMD_RE.finditer(masked):
            slug = _extract_register_slug(text, match.start())
            if not slug:
                continue
            line = _line_number(newlines, match.start())
            locations.setdefault(slug, (rel, line))
    return locations


def enrich_entry(
    entry: dict,
    locations: dict[str, tuple[str, int]] | None = None,
) -> dict:
    """Return a copy of `entry` preserving every legacy field and populating structured fields."""
    out = dict(entry)
    canonical, area, _ = resolve_topic(out["topic"])
    original = bool(out.get("original", False))
    corollaries = list(out.get("corollaries") or [])
    corollary_modules = dict(out.get("corollary_modules") or {})
    review_status, review_note = infer_review(out)
    reg_file = out.get("registry_file") or None
    reg_line = out.get("registry_line")
    if not reg_file:
        reg_line = None
        if locations and out["id"] in locations:
            reg_file, reg_line = locations[out["id"]]
    out["canonical_topic"] = canonical
    out["area"] = area
    out["original"] = original
    out["review_status"] = review_status
    out["review_note"] = review_note
    out["corollaries"] = corollaries
    if corollary_modules:
        out["corollary_modules"] = corollary_modules
    else:
        out.pop("corollary_modules", None)
    out["registry_file"] = reg_file
    out["registry_line"] = reg_line
    out["locators_verified"] = locators_verified(out)
    return out


def module_path(module: str, root: Path) -> Path:
    if not MODULE_RE.fullmatch(module):
        raise ValueError(f"Unsupported module: {module}")
    return root / (module.replace(".", "/") + ".lean")


def load_lean_registry(
    root: Path = ROOT,
    *,
    check_build: bool = True,
    results_export: Path | None = None,
) -> dict:
    """Export canonical Lean entries only after Lake confirms their outputs are current.

    When `results_export` is provided, read the precomputed `scripts/ExportResults.lean` JSON
    payload from disk instead of invoking Lake/Lean again. Checked declarations do not establish
    paper correspondence: recorded citations still require source review, independently of
    successful elaboration and export.
    """
    if results_export is not None:
        raw = results_export.read_text(encoding="utf-8")
    else:
        if check_build:
            subprocess.run(
                ["lake", "build", "--no-build", "CslibFrontierResults"],
                cwd=root,
                text=True,
                check=True,
                capture_output=True,
            )
        exported = subprocess.run(
            ["lake", "env", "lean", "--run", "scripts/ExportResults.lean"],
            cwd=root,
            text=True,
            check=True,
            capture_output=True,
        )
        raw = exported.stdout
    try:
        manifest = json.loads(raw)
    except (json.JSONDecodeError, TypeError) as error:
        raise ValueError("Lean registry exporter did not produce valid JSON") from error
    return manifest


def collect(
    root: Path = ROOT,
    *,
    check_build: bool = True,
    results_export: Path | None = None,
) -> list[dict]:
    if check_build and results_export is None:
        manifest = load_lean_registry(root)
    else:
        manifest = load_lean_registry(
            root, check_build=check_build, results_export=results_export
        )
    if not isinstance(manifest, dict) or manifest.get("schema_version") != 1:
        raise ValueError("Unsupported registry schema")
    if not isinstance(manifest.get("results"), list):
        raise ValueError("Registry results must be a list")
    raw_entries: list[dict] = []
    for entry in manifest["results"]:
        if not isinstance(entry, dict) or entry.get("source_review") not in REVIEW_STATUSES:
            raise ValueError(
                f"Inventory entries must identify source_review as one of {REVIEW_STATUSES}"
            )
        raw_entries.append(entry)
    validate(raw_entries, root)
    needs_locations = any(not entry.get("registry_file") for entry in raw_entries)
    locations = resolve_registry_locations(root) if needs_locations else None
    return [enrich_entry(entry, locations) for entry in raw_entries]


def _is_strict_int(value: object) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def validate(
    entries: list[dict],
    root: Path,
    *,
    from_source: bool = False,
    legacy_unverified_reviewed: frozenset[str] = LEGACY_UNVERIFIED_REVIEWED_IDS,
) -> None:
    bib_text = (root / "references.bib").read_text(encoding="utf-8")
    bib_keys = set(check_hygiene.BIB_KEY_RE.findall(bib_text))
    ids: set[str] = set()
    declarations: set[str] = set()
    reg_line_counts: dict[str, int] = {}
    required_keys = (
        ("id", "title", "topic", "scope")
        if from_source
        else ("id", "title", "topic", "module", "scope")
    )
    for entry in entries:
        for key in required_keys:
            if not isinstance(entry.get(key), str) or not entry[key].strip():
                raise ValueError(f"Result needs a nonempty {key}")
        if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", entry["id"]) or entry["id"] in ids:
            raise ValueError(f"Invalid or duplicate result id: {entry['id']}")
        ids.add(entry["id"])
        if not from_source:
            source = module_path(entry["module"], root)
            if not source.is_file():
                raise ValueError(f"Missing result module: {entry['module']}")
        else:
            if entry.get("module") and not module_path(entry["module"], root).is_file():
                raise ValueError(f"Missing result module: {entry['module']}")
            for cand in entry.get("candidate_modules") or ():
                if not isinstance(cand, str) or not module_path(cand, root).is_file():
                    raise ValueError(f"Missing result module: {cand!r}")
        original = entry.get("original", False)
        if not isinstance(original, bool):
            raise ValueError(f"Result original flag must be a bool: {entry['id']}")
        source_review = entry.get("source_review", "recorded")
        if source_review not in REVIEW_STATUSES:
            raise ValueError(f"Unsupported source_review status {source_review!r}: {entry['id']}")
        review_status = entry.get("review_status", source_review)
        if review_status not in REVIEW_STATUSES:
            raise ValueError(f"Unsupported review_status {review_status!r}: {entry['id']}")
        review_note = entry.get("review_note", "")
        if not isinstance(review_note, str):
            raise ValueError(f"Result review_note must be a string: {entry['id']}")
        if review_note and not review_note.strip():
            raise ValueError(f"Result review_note must not be whitespace-only: {entry['id']}")
        if source_review != "recorded" or review_status != "recorded":
            if not review_note.strip():
                raise ValueError(
                    f"Non-recorded review status requires a nonempty review_note: {entry['id']}"
                )
        if "human_reviewed" in (source_review, review_status) and _AGENT_NOTE_RE.search(
            review_note
        ):
            raise ValueError(
                f"Agent review must not be recorded as human_reviewed: {entry['id']}"
            )
        if not isinstance(entry.get("theorems"), list) or not entry["theorems"]:
            raise ValueError(f"No theorems for {entry['id']}")
        primary_names: set[str] = set()
        for name in entry["theorems"]:
            if not isinstance(name, str) or not name or any(c.isspace() for c in name):
                raise ValueError(f"Invalid theorem name: {name!r}")
            if (not from_source and name in declarations) or name in primary_names:
                raise ValueError(f"Duplicate theorem: {name}")
            declarations.add(name)
            primary_names.add(name)
        corollaries = entry.get("corollaries", [])
        if not isinstance(corollaries, list):
            raise ValueError(f"Corollaries must be a list: {entry['id']}")
        seen_corollaries: set[str] = set()
        for name in corollaries:
            if not isinstance(name, str) or not name or any(c.isspace() for c in name):
                raise ValueError(f"Invalid corollary name: {name!r}")
            if name in primary_names or name in seen_corollaries:
                raise ValueError(f"Duplicate corollary theorem: {name}")
            seen_corollaries.add(name)
        corollary_modules = entry.get("corollary_modules", {})
        if not isinstance(corollary_modules, dict):
            raise ValueError(f"corollary_modules must be an object: {entry['id']}")
        for name, mod in corollary_modules.items():
            if name not in seen_corollaries:
                raise ValueError(f"Unknown corollary in corollary_modules: {name}")
            if not isinstance(mod, str) or not module_path(mod, root).is_file():
                raise ValueError(f"Missing corollary module for {name}: {mod!r}")
        reg_file = entry.get("registry_file")
        reg_line = entry.get("registry_line")
        if reg_file not in (None, ""):
            if not isinstance(reg_file, str) or not REGISTRY_FILE_RE.fullmatch(reg_file):
                raise ValueError(f"Invalid registry_file for {entry['id']}: {reg_file!r}")
            reg_path = root / reg_file
            if not reg_path.is_file():
                raise ValueError(f"Missing registry_file for {entry['id']}: {reg_file}")
            if reg_line is not None:
                if not _is_strict_int(reg_line) or reg_line < 1:
                    raise ValueError(f"Invalid registry_line for {entry['id']}: {reg_line!r}")
                max_line = reg_line_counts.get(reg_file)
                if max_line is None:
                    max_line = len(reg_path.read_text(encoding="utf-8").splitlines())
                    reg_line_counts[reg_file] = max_line
                if reg_line > max(1, max_line):
                    raise ValueError(
                        f"Out-of-range registry_line {reg_line} in {reg_file}: {entry['id']}"
                    )
        elif reg_line is not None and (not _is_strict_int(reg_line) or reg_line < 1):
            raise ValueError(f"Invalid registry_line for {entry['id']}: {reg_line!r}")
        if not isinstance(entry.get("sources"), list):
            raise ValueError(f"Sources must be a list: {entry['id']}")
        if not original and not entry["sources"]:
            raise ValueError(f"Recorded sources required: {entry['id']}")
        seen: set[str] = set()
        for reference in entry["sources"]:
            if not isinstance(reference, dict) or reference.get("bib_key") not in bib_keys:
                raise ValueError(f"Unknown bibliography reference: {reference!r}")
            key = reference["bib_key"]
            if key in seen:
                raise ValueError(f"Duplicate reference: {key}")
            seen.add(key)
            if "source_theorem" not in reference:
                raise ValueError(f"Missing source theorem identifier: {key}")
            source_theorem = reference["source_theorem"]
            if source_theorem is not None and (
                not isinstance(source_theorem, str) or not source_theorem.strip()
            ):
                raise ValueError(f"Invalid source theorem identifier: {key}")
            locator = reference.get("locator")
            if locator is not None and (not isinstance(locator, str) or not locator.strip()):
                raise ValueError(f"Invalid source locator: {key}")
        effective_review = (
            review_status if review_status != "recorded" else infer_review(entry)[0]
        )
        if (
            effective_review != "recorded"
            and not locators_verified(entry)
            and entry["id"] not in legacy_unverified_reviewed
        ):
            unverified_keys = ", ".join(
                ref["bib_key"]
                for ref in entry["sources"]
                if not _source_locator_verified(ref)
            )
            raise ValueError(
                f"Reviewed result {entry['id']!r} ({effective_review}) has unverified source "
                f"theorem/locator for {unverified_keys}: keep paywalled or unverified historical "
                "credit in `scope` or `reviewNote` (not `sources`), move `pagination unverified` "
                "caveats out of `locator` into `reviewNote`/`scope`, or keep "
                "`review := .recorded` until every cited entry in `sources` is verified."
            )


def validate_constants(entries: list[dict], constants: dict[str, dict]) -> None:
    for entry in entries:
        for name in entry["theorems"]:
            row = constants.get(name)
            if not row or row["m"] != entry["module"] or row["k"] != "thm" or not row["e"]:
                raise ValueError(f"Not a public theorem defined in {entry['module']}: {name}")
        cor_mods = entry.get("corollary_modules") or {}
        for name in entry.get("corollaries") or []:
            row = constants.get(name)
            expected_mod = cor_mods.get(name)
            if not row or row["k"] != "thm" or not row["e"]:
                raise ValueError(f"Corollary is not a public theorem: {name}")
            if expected_mod and row["m"] != expected_mod:
                raise ValueError(f"Not a public theorem defined in {expected_mod}: {name}")


def compiled_constants(entries: list[dict], *, check_build: bool = True) -> dict[str, dict]:
    mod_set = {e["module"] for e in entries}
    for entry in entries:
        mod_set.update((entry.get("corollary_modules") or {}).values())
    modules = sorted(mod_set)
    if check_build:
        # Do not certify a renamed/removed declaration from stale local output. CI has already
        # built these modules, so this is a cheap freshness assertion rather than another build.
        lean_outputs.run(["lake", "build", "--no-build", *modules], capture_output=True)
    constants, _ = lean_outputs.load_constants(lean_outputs.DEFAULT_BUILD_DIR, modules)
    return constants


# --- Pure-Python source reader (for cold checkouts without compiled `.olean`s) -----------------

_LEAN_STR_ESCAPE = {"n": "\n", "t": "\t", "r": "\r", '"': '"', "\\": "\\", "'": "'"}
_SOURCE_ITEM_RE = re.compile(
    r"\{\s*paper\s*:=\s*(?P<key>[A-Za-z0-9_]+)\s*,"
    r'\s*theorem\s*:=\s*(?P<thm>unverified|"(?:[^"\\]|\\.)*"|r(?P<thash>#*)"(?:.*?)"(?P=thash))\s*,'
    r'\s*locator\s*:=\s*(?P<loc>unverified|"(?:[^"\\]|\\.)*"|r(?P<lhash>#*)"(?:.*?)"(?P=lhash))\s*\}',
    re.S,
)


def _unescape_lean_str(token: str) -> str:
    """Decode a Lean double-quoted string literal, including line-continuation `\\<newline>`."""
    inner = token[1:-1]
    inner = re.sub(r"\\\r?\n[ \t]*", "", inner)
    out: list[str] = []
    i = 0
    while i < len(inner):
        if inner[i] == "\\" and i + 1 < len(inner):
            nxt = inner[i + 1]
            out.append(_LEAN_STR_ESCAPE.get(nxt, nxt))
            i += 2
        else:
            out.append(inner[i])
            i += 1
    return "".join(out)


_LEAN_STR_TOKEN_RE = re.compile(r'"(?:[^"\\]|\\.)*"', re.S)
_LITERAL_START_RE = re.compile(r'[\'"]|(?<![\w\'!?.])r#*"')


def _match_lean_str_with_end(block: str, pos: int) -> tuple[str, int] | None:
    """Decode a Lean ordinary (`"..."`) or raw (`r#*"..."#*`) string starting at `block[pos:]`."""
    if pos >= len(block):
        return None
    if block[pos] == '"':
        sm = _LEAN_STR_TOKEN_RE.match(block, pos)
        return (_unescape_lean_str(sm.group(0)), sm.end()) if sm else None
    if block[pos] == "r":
        hashes_end = pos + 1
        while hashes_end < len(block) and block[hashes_end] == "#":
            hashes_end += 1
        if hashes_end < len(block) and block[hashes_end] == '"':
            close = '"' + "#" * (hashes_end - pos - 1)
            end = block.find(close, hashes_end + 1)
            if end != -1:
                return block[hashes_end + 1 : end], end + len(close)
    return None


def _extract_register_slug(text: str, pos: int) -> str | None:
    """Extract the slug string from a `register_result <str> where` header at `text[pos:]`."""
    id_m = REGISTER_CMD_RE.match(text, pos)
    if id_m:
        return id_m.group(1)
    prefix = _REGISTER_PREFIX_RE.match(text, pos)
    if not prefix:
        return None
    slug_res = _match_lean_str_with_end(text, prefix.end())
    if slug_res is None:
        return None
    slug, end_pos = slug_res
    return slug if _REGISTER_WHERE_RE.match(text, end_pos) else None


def _mask_strings_from_masks(comment_masked: str, syntax_masked: str) -> str:
    """Restore outer `"` delimiters for string/raw-string literals onto `syntax_masked`.

    `comment_masked` and `syntax_masked` come from `check_hygiene.masks(text)`, which already
    lexes nested comments, ordinary strings, raw strings (`r#*"..."#*`), and char literals
    (`'"'`). Character literals remain blanked while string and raw-string literals keep outer
    `"` delimiters and blanked interiors at exact character offsets and newlines.
    """
    out = list(syntax_masked)
    i = 0
    size = len(comment_masked)
    while i < size:
        match = _LITERAL_START_RE.search(comment_masked, i)
        if not match:
            break
        j = match.start()
        tok = match.group(0)
        if tok == "'":
            lit = check_hygiene.CHAR_LITERAL.match(comment_masked, j)
            i = lit.end() if lit else j + 1
        elif tok == '"':
            pos = j + 1
            while pos < size:
                sm = check_hygiene.STRING_SPECIAL.search(comment_masked, pos)
                if not sm:
                    raise ValueError("Unterminated comment or string")
                hit = sm.start()
                if comment_masked[hit] == "\\" and hit + 1 < size:
                    pos = hit + 2
                else:
                    out[j] = '"'
                    out[hit] = '"'
                    i = hit + 1
                    break
            else:
                raise ValueError("Unterminated comment or string")
        else:
            close = '"' + tok[1:-1]
            end = comment_masked.find(close, match.end())
            if end < 0:
                raise ValueError("Unterminated comment or string")
            close_end = end + len(close)
            out[j] = '"'
            out[close_end - 1] = '"'
            i = close_end
    return "".join(out)


def mask_comments_and_strings(text: str) -> str:
    """Blank Lean comments, char literals, and string/raw-string interiors (keeping quote
    delimiters on strings/raw strings and exact offsets/newlines)."""
    comment_masked, syntax_masked = check_hygiene.masks(text)
    return _mask_strings_from_masks(comment_masked, syntax_masked)


class _MalformedFieldError(ValueError):
    """Raised when a bracketed `register_result` field is present but syntactically malformed."""


def _extract_bracket_field(field: str, masked: str) -> tuple[int, int] | None:
    """Return `(inner_start, inner_end)` for a balanced `field := [...]` clause in `masked`.

    `masked` must already have comments and string interiors blanked so brackets inside prose or
    comments cannot skew nesting. Returns `None` if `field :=` is absent; raises
    `_MalformedFieldError` if `field :=` is present without a balanced `[...]` list or repeats.
    """
    pattern = re.compile(rf"(?<![.\w']){field}\s*:=\s*")
    m = pattern.search(masked)
    if not m:
        return None
    pos = m.end()
    if pos >= len(masked) or masked[pos] != "[":
        raise _MalformedFieldError(f"Expected '[' after `{field} :=`")
    depth = 1
    i = pos + 1
    n = len(masked)
    while i < n and depth > 0:
        ch = masked[i]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                if pattern.search(masked, i + 1):
                    raise _MalformedFieldError(f"Duplicate `{field} :=` field")
                return pos + 1, i
        i += 1
    raise _MalformedFieldError(f"Unclosed '[' in `{field} :=`")


def _extract_str_field(field: str, block: str, masked: str) -> str | None:
    """Read `field := "..."` (or `r#"..."#`) at syntax level (ignoring comments/strings)."""
    m = re.search(rf"(?<![.\w']){field}\s*:=\s*", masked)
    if not m:
        return None
    res = _match_lean_str_with_end(block, m.end())
    return res[0] if res is not None else None


def parse_source_registry(root: Path = ROOT, *, strict: bool = False) -> list[dict]:
    """Parse `register_result` entries directly from `CslibFrontierResults/` source text.

    Comments and string literals are masked via `mask_comments_and_strings` before matching field
    keywords so prose inside `scope` cannot spoof optional clauses. Used by `--from-source`
    (exercised against the live tree in `test_results_registry.py` during `source-checks`) and
    offline tools when a built `CslibFrontierResults` library is unavailable; `lean-checks`
    additionally runs compiled validation via `collect()`.
    """
    entries: list[dict] = []
    for path in registry_source_files(root):
        rel = path.relative_to(root).as_posix()
        text = path.read_text(encoding="utf-8")
        comment_masked, syntax_masked = check_hygiene.masks(text)
        masked_file = _mask_strings_from_masks(comment_masked, syntax_masked)
        newlines = _newline_offsets(text)
        imports = list(dict.fromkeys(m.group(1) for m in _IMPORT_RE.finditer(masked_file)))
        matches = list(_MASKED_REGISTER_CMD_RE.finditer(masked_file))
        for idx, match in enumerate(matches):
            start = match.start()
            end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
            line = _line_number(newlines, start)
            slug = _extract_register_slug(text, start)
            if not slug:
                if strict:
                    raise ValueError(f"Could not parse register_result header in {rel}:{line}")
                continue
            block = text[start:end]
            masked = masked_file[start:end]
            title = _extract_str_field("title", block, masked)
            topic = _extract_str_field("topic", block, masked)
            scope = _extract_str_field("scope", block, masked)
            try:
                thms_span = _extract_bracket_field("theorems", masked)
                cors_span = _extract_bracket_field("corollaries", masked)
                srcs_span = _extract_bracket_field("sources", masked)
            except _MalformedFieldError as err:
                if strict:
                    raise ValueError(
                        f"Could not parse register_result {slug!r} in {rel}:{line}: {err}"
                    ) from err
                continue
            if title is None or topic is None or scope is None or thms_span is None:
                if strict:
                    raise ValueError(
                        f"Could not parse register_result {slug!r} in {rel}:{line}"
                    )
                continue
            orig_m = re.search(r"(?<![.\w'])original\s*:=\s*(true|false)\b", masked)
            rev_m = re.search(
                r"(?<![.\w'])review\s*:=\s*(\.?(?:recorded|agentReviewed|externalAgentReviewed|humanReviewed))\b",
                masked,
            )
            review_note = _extract_str_field("reviewNote", block, masked) or ""

            def parse_idents(raw: str) -> list[str]:
                return [tok.strip() for tok in raw.split(",") if tok.strip()]

            theorems = parse_idents(masked[thms_span[0] : thms_span[1]])
            corollaries = (
                parse_idents(masked[cors_span[0] : cors_span[1]]) if cors_span is not None else []
            )
            sources = []
            if srcs_span is not None:
                src_start, src_end = srcs_span
                raw_srcs = comment_masked[start + src_start : start + src_end]
                for sm in _SOURCE_ITEM_RE.finditer(raw_srcs):
                    key = sm.group("key")
                    raw_thm = sm.group("thm")
                    raw_loc = sm.group("loc")
                    thm_val = None if raw_thm == "unverified" else _match_lean_str_with_end(raw_thm, 0)
                    loc_val = None if raw_loc == "unverified" else _match_lean_str_with_end(raw_loc, 0)
                    sources.append(
                        {
                            "bib_key": key,
                            "source_theorem": None if thm_val is None else thm_val[0],
                            "locator": None if loc_val is None else loc_val[0],
                        }
                    )
                if strict:
                    expected_srcs = len(
                        re.findall(r"\bpaper\s*:=", masked[src_start:src_end])
                    )
                    if len(sources) != expected_srcs or (raw_srcs.strip() and not sources):
                        raise ValueError(
                            f"Could not parse all source items for {slug!r} in {rel}:{line} "
                            f"(parsed {len(sources)} of {expected_srcs})"
                        )
            source_review = LEAN_REVIEW_MAP.get(rev_m.group(1), "recorded") if rev_m else "recorded"
            owner = imports[0] if len(imports) == 1 else ""
            raw_entry = {
                "id": slug,
                "title": title,
                "topic": topic,
                "module": owner,
                "candidate_modules": imports,
                "theorems": theorems,
                "corollaries": corollaries,
                "sources": sources,
                "original": bool(orig_m and orig_m.group(1) == "true"),
                "source_review": source_review,
                "review_note": review_note,
                "registry_file": rel,
                "registry_line": line,
                "scope": scope,
            }
            entries.append(enrich_entry(raw_entry))
    return entries


def collect_from_source(root: Path | None = None) -> list[dict]:
    """Parse and validate `CslibFrontierResults/` directly from Lean sources (no build needed)."""
    target = ROOT if root is None else root
    entries = parse_source_registry(target, strict=True)
    validate(entries, target, from_source=True)
    return entries


# --- Rendering ---------------------------------------------------------------------------------


def bibliography_links(root: Path) -> dict[str, str]:
    text = (root / "references.bib").read_text(encoding="utf-8")
    newlines = _newline_offsets(text)
    return {
        m.group(1): REPOSITORY + "references.bib#L" + str(_line_number(newlines, m.start()))
        for m in check_hygiene.BIB_KEY_RE.finditer(text)
    }


def _format_sources_line(entry: dict, links: dict[str, str]) -> str:
    review = entry.get("review_status") or entry.get("source_review") or "recorded"
    is_original = bool(entry.get("original", False))
    if not entry["sources"] and is_original:
        label = f"Provenance ({review}): library-original result (no external source endpoint)"
    else:
        sources = [
            f"[{r['bib_key']}]({links[r['bib_key']]})"
            + (
                f" ({r['source_theorem']})"
                if r["source_theorem"]
                else " (source theorem not yet identified)"
            )
            + (
                f" ({r['locator']})"
                if r.get("locator")
                else " (section/page locator not collected)"
            )
            for r in entry["sources"]
        ]
        prefix = "Original result; background references" if is_original else "References"
        label = f"{prefix} ({review}): " + ", ".join(sources)
    reg_file = entry.get("registry_file")
    reg_line = entry.get("registry_line")
    if reg_file:
        anchor = f"#L{reg_line}" if reg_line else ""
        label += f" · [registry]({REPOSITORY}{reg_file}{anchor})"
    return label


def markdown(entries: list[dict], root: Path = ROOT, papers: bool = False) -> str:
    links = bibliography_links(root)
    title = (
        "Referenced works: initial inventory"
        if papers
        else "Formalized results: initial inventory"
    )
    lines = [
        "# " + title,
        "",
        "Incomplete coverage. Source locators are recorded from repository documentation,",
        "not newly source-verified. Agent source checks are not human reviews.",
        "",
    ]
    groups: dict[str, list[dict]] = {}
    original_only: list[dict] = []
    for raw in entries:
        entry = raw if "canonical_topic" in raw else enrich_entry(raw)
        if papers:
            if not entry["sources"] and entry.get("original"):
                original_only.append(entry)
                continue
            keys = [r["bib_key"] for r in entry["sources"]]
        else:
            keys = [entry["canonical_topic"]]
        for key in keys:
            groups.setdefault(key, []).append(entry)

    def render_entry(entry: dict) -> None:
        heading = entry["title"] + (" *(original)*" if entry.get("original") else "")
        lines.extend([f"### {heading}", "", entry["scope"], ""])
        for name in entry["theorems"]:
            target = API + entry["module"].replace(".", "/") + ".html#" + quote(name)
            lines.append(f"- [`{name}`]({target})")
        cor_mods = entry.get("corollary_modules") or {}
        for name in entry.get("corollaries") or []:
            mod = cor_mods.get(name, entry["module"])
            target = API + mod.replace(".", "/") + ".html#" + quote(name)
            lines.append(f"- Corollary: [`{name}`]({target})")
        lines.extend(["", _format_sources_line(entry, links), ""])

    for group, results in sorted(groups.items()):
        label = f"[{group}]({links[group]})" if papers else group
        lines.extend([f"## {label}", ""])
        for entry in results:
            render_entry(entry)
    if papers and original_only:
        lines.extend(["## Original results (no external source)", ""])
        for entry in original_only:
            render_entry(entry)
    return "\n".join(lines)


def topics_report(entries: list[dict]) -> str:
    """Markdown summary of the area taxonomy, canonical topic merges, and review tiers."""
    enriched = [e if "canonical_topic" in e else enrich_entry(e) for e in entries]
    by_area: dict[str, Counter[str]] = defaultdict(Counter)
    raw_by_canonical: dict[str, Counter[str]] = defaultdict(Counter)
    reviews: Counter[str] = Counter()
    verified_locators = 0
    originals = 0
    for entry in enriched:
        by_area[entry["area"]][entry["canonical_topic"]] += 1
        raw_by_canonical[entry["canonical_topic"]][" ".join(entry["topic"].split())] += 1
        reviews[entry["review_status"]] += 1
        if entry["locators_verified"]:
            verified_locators += 1
        if entry["original"]:
            originals += 1
    distinct_raw = sum(len(v) for v in raw_by_canonical.values())
    distinct_canon = len(raw_by_canonical)
    active_areas = [a for a in AREA_ORDER if by_area.get(a)]
    lines = [
        "# Results registry taxonomy and review status",
        "",
        f"- **Results:** {len(enriched)} ({originals} library-original; "
        f"{verified_locators}/{len(enriched)} with complete theorem/locator fields)",
        f"- **Topics:** {distinct_raw} authored topic string(s) mapped to "
        f"{distinct_canon} canonical topic(s) across {len(active_areas)} area(s)",
        "- **Review provenance (agent review is never human review):** "
        + ", ".join(f"`{tier}`: {reviews[tier]}" for tier in REVIEW_STATUSES),
        "",
    ]
    area_rank = {a: i for i, a in enumerate(AREA_ORDER)}
    for area in sorted(by_area, key=lambda a: (area_rank.get(a, len(AREA_ORDER)), a)):
        topic_counts = by_area[area]
        total = sum(topic_counts.values())
        lines.extend([
            f"## {area} ({total})",
            "",
            "| Canonical topic | Results | Authored aliases merged |",
            "|---|---:|---|",
        ])
        for canon, count in sorted(topic_counts.items(), key=lambda kv: (-kv[1], kv[0].lower())):
            aliases = [
                f"`{raw}` ({n})"
                for raw, n in sorted(raw_by_canonical[canon].items())
                if raw != canon
            ]
            alias_cell = ", ".join(aliases) if aliases else "—"
            lines.append(f"| {canon} | {count} | {alias_cell} |")
        lines.append("")
    missing = unmapped_topics(enriched)
    if missing:
        lines.extend(["## Unmapped freeform topics", ""])
        for raw, ids in missing.items():
            sample = ", ".join(f"`{i}`" for i in ids[:5])
            extra = f" (+{len(ids) - 5} more)" if len(ids) > 5 else ""
            lines.append(f"- `{raw}` ({len(ids)}): {sample}{extra}")
        lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--compiled", action="store_true", help="require built public theorem metadata"
    )
    parser.add_argument(
        "--from-source",
        action="store_true",
        help="parse and validate CslibFrontierResults/ directly from Lean sources (no build needed)",
    )
    parser.add_argument("--markdown", action="store_true", help="print the result/topic index")
    parser.add_argument(
        "--json", action="store_true", help="print the combined inventory as JSON"
    )
    parser.add_argument(
        "--papers", action="store_true", help="print the index grouped by bibliography key"
    )
    parser.add_argument(
        "--topics",
        action="store_true",
        help="print the canonical topic/area taxonomy and review-provenance summary",
    )
    parser.add_argument(
        "--warn-unmapped-topics",
        action="store_true",
        help="emit warnings on stderr for freeform topics absent from CANONICAL_TOPICS",
    )
    parser.add_argument(
        "--strict-topics",
        action="store_true",
        help="fail if any entry uses a freeform topic absent from CANONICAL_TOPICS",
    )
    parser.add_argument(
        "--no-build-check",
        action="store_true",
        help="skip `lake build --no-build` freshness checks (caller already verified build outputs)",
    )
    parser.add_argument(
        "--results-export",
        type=Path,
        default=None,
        metavar="FILE",
        help="read precomputed `scripts/ExportResults.lean` JSON output from FILE instead of spawning Lean",
    )
    args = parser.parse_args(argv)
    if args.from_source and (
        args.compiled or args.markdown or args.papers or args.results_export is not None
    ):
        parser.error(
            "--from-source cannot be combined with --compiled, --markdown, --papers, or --results-export"
        )
    try:
        if args.from_source:
            entries = collect_from_source()
        elif not args.no_build_check and args.results_export is None:
            entries = collect()
        else:
            entries = collect(
                check_build=not args.no_build_check,
                results_export=args.results_export,
            )
        if args.compiled:
            constants = (
                compiled_constants(entries)
                if not args.no_build_check
                else compiled_constants(entries, check_build=False)
            )
            validate_constants(entries, constants)
        missing = unmapped_topics(entries)
        if missing and (args.warn_unmapped_topics or args.strict_topics):
            for raw, ids in missing.items():
                print(
                    f"warning: unmapped topic {raw!r} on {len(ids)} result(s) "
                    f"(e.g. {ids[0]})",
                    file=sys.stderr,
                )
            if args.strict_topics:
                parser.exit(1, f"Registry error: {len(missing)} unmapped topic(s)\n")
        if args.json:
            print(json.dumps({"schema_version": 1, "results": entries}, indent=2,
                             ensure_ascii=False))
        elif args.topics:
            print(topics_report(entries))
        elif args.markdown or args.papers:
            print(markdown(entries, papers=args.papers))
        else:
            keys = {r["bib_key"] for e in entries for r in e["sources"]}
            canon_count = len({e["canonical_topic"] for e in entries})
            human = sum(1 for e in entries if e["review_status"] == "human_reviewed")
            ext_agent = sum(
                1 for e in entries if e["review_status"] == "external_agent_reviewed"
            )
            orig = sum(1 for e in entries if e["original"])
            orig_part = f"; {orig} original" if orig else ""
            print(
                f"{len(entries)} result groups{orig_part}; "
                f"{sum(len(e['theorems']) for e in entries)} theorems; "
                f"{len(keys)} bibliography keys; {canon_count} canonical topics "
                f"({human} human-reviewed, {ext_agent} outside-fleet agent-checked). "
                "Coverage/source review remain incomplete."
            )
    except subprocess.CalledProcessError as error:
        parser.exit(
            1,
            "Registry export/metadata check failed; build CslibFrontierResults and the "
            "registered modules first.\n" + (error.stderr or str(error)),
        )
    except (ValueError, OSError, KeyError, TypeError) as error:
        parser.exit(1, f"Registry error: {error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
