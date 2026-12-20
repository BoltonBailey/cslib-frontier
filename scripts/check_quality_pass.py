#!/usr/bin/env python3
"""Advisory check for `Quality pass:` (`Q1`–`Q5`) in post-#10911 library PR descriptions.

Usage: python3 scripts/check_quality_pass.py (--pr N | --file PATH | --event PATH)
           [--base REF] [--root DIR] [--created-at ISO] [--cutoff ISO] [--github] [--strict]

Recognized PR template grammar (linear `O(n)` scan; general Markdown is out of scope):
- Preprocessing strips fenced code blocks (``` / ~~~, 0–3 leading spaces) and closed `<!-- -->`.
- Header: column-0 standalone line (case-insensitive, optional trailing spaces/tabs): plain
  `Quality pass:` (or wrapped in `**` / `` ` ``; optional parenthetical `(Q1–Q5)`; `:` required
  outside headings unless followed by a setext underline `===`/`---` or a `Q1`–`Q5` list item),
  or ATX heading (`#`–`######` + space/tab) with optional trailing `:`. The last recognized
  header wins.
- Items: column-0 `-` or `*` list lines (with optional task-list checkbox `[ ]`/`[x]`/`[X]`) for
  `Q1`–`Q5` (case-insensitive, optional `**` / `` ` ``), skipping range lines (`- Q1–Q5: ...`).
  Optional template labels (`Reuse (...):`, `Proofs —`, `(Reuse):`) are stripped. If a tag
  repeats, the last occurrence wins.
- Wrapped answers: indented non-blank lines (`  ` / `\\t`) attach across blank lines (including
  sub-bullets and indented headings like `  #### Details`); unindented non-bullet lines attach
  without a blank line. Blocks end at a column-0 ATX heading, thematic break (`---`/`***`/`___`),
  or unindented prose after a blank line once any `Q1`–`Q5` list line has been seen.
- Placeholders: empty text, ellipses/punctuation, stripped comments, bare labels, `<...>` (except
  `http(s)://`), `TODO`/`TBD`/etc., and status tags with empty/placeholder payloads.
- Machine-verified refactor receipts: on signature-preserving refactor PRs, a valid 3-line
  `cslib-check receipt:` block emitted by `scripts/cslib_check.py --pr-receipt` (with a clean hex
  `head=` matching the PR head when known, `sig_unchanged: PASS (strict, N module(s)...)` for
  `N >= 1`, `axioms: PASS (...)`, `proof_lengths: PASS|WARN (...)`, and `lint: PASS (...)`) is
  accepted in place of a manual `Quality pass:` (`Q1`–`Q5`) block.
- Other layouts (mentions of `Quality pass` or >=2 distinct `Q1`–`Q5` tags outside this form:
  `Quality pass: Q1–Q5`, inline prose, tables, `### Q1` headings, non-list blocks) get a
  non-blocking format advisory. `policy/review.md`'s author-review requirement still applies to
  every accepted format.

Inspects only the `pull_request.body` event snapshot (`opened`/`synchronize`/`reopened`). It can miss
a complete, current pass supplied later in a description edit or author comment. Pre-cutoff
(`#10911`) and non-library PRs emit nothing and exit 0. Default exit is 0; `--strict` reports a missing block or item,
or a placeholder, with exit 1.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import subprocess
import sys

if __package__:
    from .github_actions import escape_github as escape
else:
    from github_actions import escape_github as escape

ROOT = Path(__file__).resolve().parents[1]
TITLE = "Quality pass notice"
ITEMS = ("Q1", "Q2", "Q3", "Q4", "Q5")
STATUS_TAGS = ("changed", "checked", "declined", "n/a")
# PR #10911 (`b7b7fcefdb9d5fc858ca3af7f61165fb152d33ea`) GitHub `mergedAt` (strict `>`).
TEMPLATE_CUTOFF = "2026-12-04T14:55:22Z"

_HDR_INNER = r"quality[ \t]+pass(?:[ \t]+\(`?q1`?[ \t]*[–—\-][ \t]*`?q5`?\))?"
_HDR_RE = re.compile(
    rf"(?:(?P<w>\*\*|`){_HDR_INNER}(?P<wc>:)?(?P=w)(?P<ac>:)?|{_HDR_INNER}(?P<pc>:)?)\Z",
    re.I,
)
_ATX_RE = re.compile(r"#{1,6}(?:[ \t]+|$)")
_ATX_CLOSE_RE = re.compile(r"[ \t]+#+\Z")
_SETEXT_RE = re.compile(r"(?:=+|-+)[ \t]*\Z")
_BULLET_RE = re.compile(r"[-*][ \t]+")
_ITEM_RE = re.compile(
    r"[-*][ \t]+(?:\[[ xX]\][ \t]+)?(?:\*\*|`)?(?P<tag>Q[1-5])\b(?:\*\*|`)?(?P<rest>.*)",
    re.I,
)
_RANGE_RE = re.compile(r"[ \t]*[–—\-][ \t]*(?:\*\*|`)?Q[2-5]\b", re.I)
_DELIM_RE = re.compile(
    r"[()\n]|:(?!=|//)(?:[*_`]+(?=[ \t\n]|\Z))?"
    r"|(?<=[ \t])[—–-][*_`]*(?=[ \t\n]|\Z)|\.[*_`]*(?=[ \t\n])"
)
_LABEL_TOK_RE = re.compile(r"[()]|[^\s&/,.;:!?`—–\-…()]+")
_OTHER_QP_RE = re.compile(r"\bquality[ \t]+pass\b", re.I)
_Q_TAG_RE = re.compile(r"\bQ[1-5]\b")
_BOUND = r"(?:(?=\s|[/.,:;!?—–\-)\]}>\"'`*]|_+(?!\w))|\Z)"
_STATUS_RE = re.compile(rf"(?:changed|checked|declined|n/a){_BOUND}", re.I)
_INFORMAL_RE = re.compile(rf"(?:pass|passed|cleaned|clean|done|skipped|ok){_BOUND}", re.I)
_JOIN_RE = re.compile(r"[ \t*_`\])}>\"']*(?:/|,|&|\band\b)[ \t*_`\[(<\"']*", re.I)
_TAIL_RE = re.compile(r"[\s*_`\])}>\"'.,:;!?—–\-/]*(?:\[[ xX]\][ \t]+)?")
_LEAD_BULLET_RE = re.compile(r"(?:[-*+]|\d{1,9}[.)])[ \t]+(?:\[[ xX]\][ \t]+)?")
_LEAD_PUNCT_RE = re.compile(r"[:—–\-.](?:[*_`]+(?=[ \t\n]|\Z))?")
_ANGLE_SPAN_RE = re.compile(r"<(?!https?://)[^<>\n]+>", re.I)
_ANGLE_FILL_CHARS = frozenset(" \t\r\n*_`()[].,:;!?—–-…/")
_PLACEHOLDER_PREFIX_RE = re.compile(
    r"(?:todo|tbd|tba|fixme|xxx)[*_]*(?:(?=\s|[:,.;!?—–)\]}])|\Z)", re.I
)
_DECOR = " \t\r\n*_`[]()<>\"'.,:;!?~—–-…/"
_STATUS_LEAD = " \t\r\n*_`[(<\"'…."
_PLACEHOLDERS = frozenset({
    "todo", "tbd", "tba", "fixme", "xxx", "pending", "placeholder", "wip",
    "fill in", "fill-in", "none yet",
})
_LABELS = frozenset({
    "reuse", "shipped", "tactics", "tactic", "combinators", "combinator",
    "hypotheses", "hypothesis", "generality", "boundary", "boundaries", "values", "checks",
    "proof", "proofs", "structure", "symmetry", "length", "imports", "import",
    "public", "surface", "interface", "api", "callers", "caller", "faithfulness", "assumptions",
    "and", "or", "scope", "placement", "hygiene", "status",
})

RECEIPT_KEYS = ("sig_unchanged", "axioms", "proof_lengths", "lint")
_RECEIPT_HDR_RE = re.compile(
    r"^(?:(?:\*\*|`)?cslib-check[ \t]+receipt:(?:\*\*|`)?)(?P<rest>.*)$",
    re.I,
)
_RECEIPT_HEAD_FIELD_RE = re.compile(r"\bhead=(?P<val>\S+)")
_RECEIPT_BASE_FIELD_RE = re.compile(r"\bbase=(?P<val>\S+)")
_RECEIPT_CHANGED_FIELD_RE = re.compile(r"\bchanged=(?P<val>\S+)")
_HEX_SHA_RE = re.compile(r"^[0-9a-f]{7,40}$", re.I)
_RECEIPT_KV_RE = re.compile(
    r"^(?:\*\*|`)?(?P<key>sig_unchanged|axioms|proof_lengths|lint)(?:\*\*|`)?[ \t]*:[ \t]*(?P<val>.+)$",
    re.I,
)
_RECEIPT_STATUS_RE = re.compile(r"^(?P<status>PASS|WARN|FAIL|SKIP|not-run)\b(?P<tail>.*)$", re.I)
_STRICT_SIG_RE = re.compile(r"^\(\s*strict\s*,\s*[1-9]\d*\s+module(?:\(s\)|s)?\b", re.I)
_ZERO_MODULES_RE = re.compile(r"\b0\s+module(?:\(s\)|s)?\b", re.I)
_ADDED_COUNT_RE = re.compile(r"\b\d+\s+added\b", re.I)
_DISALLOWED_SIG_TOKENS = (
    "allow-added",
    "allow_added",
    "ignore-exposed",
    "ignore_exposed",
    "no-build-check",
    "no_build_check",
    "not-run",
    "not_run",
)


@dataclass(frozen=True)
class Report:
    """Result of checking one PR description's `Quality pass:` block or `cslib-check` receipt."""

    missing_block: bool
    format_advisory: bool
    missing_items: tuple[str, ...]
    placeholder_items: tuple[str, ...]
    missing_status_items: tuple[str, ...]
    pr_receipt: bool = False
    receipt_errors: tuple[str, ...] = ()

    @property
    def has_findings(self) -> bool:
        return (
            self.missing_block
            or bool(self.missing_items)
            or bool(self.placeholder_items)
            or bool(self.receipt_errors)
        )

    @property
    def needs_notice(self) -> bool:
        return self.has_findings or self.format_advisory or bool(self.missing_status_items)


def parse_timestamp(raw: str) -> datetime:
    t = raw.strip()
    dt = datetime.fromisoformat(t[:-1] + "+00:00" if t.endswith(("Z", "z")) else t)
    return dt.replace(tzinfo=timezone.utc) if dt.tzinfo is None else dt.astimezone(timezone.utc)


def is_post_cutoff(created_at: str, cutoff: str = TEMPLATE_CUTOFF) -> bool:
    return parse_timestamp(created_at) > parse_timestamp(cutoff)


def is_library_path(path: str) -> bool:
    return path.startswith("CslibFrontier/") and path.endswith(".lean")


def changed_library_files(root: Path, base: str) -> list[str]:
    mb = subprocess.run(["git", "merge-base", base, "HEAD"],
                        cwd=root, text=True, capture_output=True, check=False)
    ref = mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else base
    diff = subprocess.run(
        ["git", "diff", "--no-renames", "--name-only", "-z", ref, "HEAD", "--", "CslibFrontier/"],
        cwd=root, text=True, capture_output=True, check=True,
    )
    return sorted(p for p in diff.stdout.split("\0") if is_library_path(p))


def strip_fences_and_comments(text: str) -> str:
    """Strip fenced code blocks and closed HTML comments in linear time."""
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    last_close = text.rfind("-->")
    out: list[str] = []
    fence: tuple[str, int] | None = None
    pos = 0
    line_end = -1
    while pos < len(text):
        # Keep the line boundary when skipping multiple comments on the same line.
        if pos > line_end:
            line_end = text.find("\n", pos)
            if line_end == -1:
                line_end = len(text)
        in_fence = fence is not None
        if pos == 0 or text[pos - 1] == "\n":
            line = text[pos:line_end]
            marker = line.lstrip(" ")
            if len(line) - len(marker) <= 3 and marker[:1] in ("`", "~"):
                ch = marker[0]
                tail = marker.lstrip(ch)
                width = len(marker) - len(tail)
                if fence is None:
                    if width >= 3 and (ch == "~" or "`" not in tail):
                        fence = (ch, width)
                elif ch == fence[0] and width >= fence[1] and not tail.strip(" \t"):
                    fence = None
        if in_fence or fence is not None:
            out.append(text[line_end:line_end + 1])
        else:
            start = text.find("<!--", pos, line_end)
            if start != -1 and start + 4 <= last_close:
                end = text.find("-->", start + 4)
                out.append(text[pos:start])
                if text.find("\n", start, end) != -1:
                    out.append("\n")
                pos = end + 3
                continue
            out.append(text[pos:line_end + 1])
        pos = line_end + 1
    return "".join(out)


def _match_q_item(line: str) -> re.Match[str] | None:
    item = _ITEM_RE.match(line)
    if item is not None and _RANGE_RE.match(item.group("rest")) is None:
        return item
    return None


def _match_header_core(text: str) -> tuple[bool, bool]:
    """Return `(matched, has_colon)` for a trimmed header text (without ATX `#` prefix)."""
    if len(text) > 48:
        return False, False
    m = _HDR_RE.match(text)
    if m is None:
        return False, False
    wc, ac, pc = m.group("wc"), m.group("ac"), m.group("pc")
    if wc and ac:
        return False, False
    return True, bool(wc or ac or pc)


def _is_setext_underline(line: str) -> bool:
    return bool(line) and line[0] in "=-" and _SETEXT_RE.match(line) is not None


def _is_header(line: str, *, allow_colonless_plain: bool = False) -> bool:
    if not line or line[0] in " \t":
        return False
    s = line.rstrip(" \t")
    if (atx := _ATX_RE.match(s)) is not None:
        tail = _ATX_CLOSE_RE.sub("", s[atx.end():])
        matched, _ = _match_header_core(tail)
        return matched
    matched, has_colon = _match_header_core(s)
    return matched and (has_colon or allow_colonless_plain)


def _is_hr(line: str) -> bool:
    return (bool(line) and line[0] in "-*_" and line.count(line[0]) >= 3
            and not line.strip(line[0] + " \t"))


def _is_bare_label(text: str, *, allow_paren_only: bool = False) -> bool:
    depth, saw_outer, inner_ok = 0, False, True
    for m in _LABEL_TOK_RE.finditer(text):
        tok = m.group(0)
        if tok == "(":
            depth += 1
        elif tok == ")":
            depth = max(0, depth - 1)
        elif word := tok.strip("*_").lower():
            if not depth:
                if word not in _LABELS:
                    return False
                saw_outer = True
            elif inner_ok:
                inner_ok = word in _LABELS
    return saw_outer or allow_paren_only or inner_ok


def _strip_label(text: str, *, allow_paren_colon: bool) -> str:
    start = depth = 0
    for m in _DELIM_RE.finditer(text):
        tok, pos = m.group(0), m.start()
        if tok == "(":
            depth += 1
        elif tok == ")":
            depth = max(0, depth - 1)
        elif depth:
            continue
        elif tok == "\n":
            if not _is_bare_label(text[start:pos]):
                return text[start:]
            start = pos + 1
            eol = text.find("\n", start)
            nxt = text[start:] if eol == -1 else text[start:eol]
            if _STATUS_RE.match(nxt.lstrip(_STATUS_LEAD)):
                return text[start:]
            allow_paren_colon = True
        else:
            after = text[m.end():].lstrip(" \t\n")
            if tok[0] == "." and not after:
                break
            allow_paren = tok[0] == ":" and allow_paren_colon
            if _is_bare_label(text[start:pos], allow_paren_only=allow_paren):
                return after
            return text[start:]
    tail = text[start:]
    return "" if depth == 0 and _is_bare_label(tail) else tail


def _combine_answer(rest: str, continuation: list[str]) -> str:
    cont = [ln.strip() for ln in continuation if ln.strip()]
    s = rest.lstrip(" \t")
    lead = _LEAD_PUNCT_RE.match(s)
    if lead:
        s = s[lead.end():].lstrip(" \t")
    full = "\n".join((s, *cont)) if s and cont else (s or "\n".join(cont))
    if _is_bare_placeholder(full):
        return ""
    if _STATUS_RE.match((s or cont[0]).lstrip(_STATUS_LEAD)):
        return full
    return _strip_label(full, allow_paren_colon=lead is None)


def _strip_status_from(text: str, pos: int, pattern: re.Pattern[str]) -> int | None:
    n = len(text)
    while pos < n and text[pos].isspace():
        pos += 1
    if (bul := _LEAD_BULLET_RE.match(text, pos)) is not None:
        pos = bul.end()
    while pos < n and text[pos] in _STATUS_LEAD:
        pos += 1
    if (m := pattern.match(text, pos)) is None:
        return None
    pos = m.end()
    while (j := _JOIN_RE.match(text, pos)) and (nxt := pattern.match(text, j.end())):
        pos = nxt.end()
    sep = _TAIL_RE.match(text, pos)
    return sep.end() if sep else pos


def _is_angle_placeholders(text: str) -> bool:
    """True when `text` consists only of non-URL `<...>` placeholders and punctuation/decorators."""
    pos, found = 0, False
    for m in _ANGLE_SPAN_RE.finditer(text):
        if any(ch not in _ANGLE_FILL_CHARS for ch in text[pos:m.start()]):
            return False
        found = True
        pos = m.end()
    return found and all(ch in _ANGLE_FILL_CHARS for ch in text[pos:])


def _is_bare_placeholder(text: str) -> bool:
    stripped = text.strip()
    if (bul := _LEAD_BULLET_RE.match(stripped)) is not None:
        stripped = stripped[bul.end():].strip()
    trimmed = stripped.strip("*_`")
    if _is_angle_placeholders(trimmed):
        return True
    s = trimmed.strip(_DECOR)
    if not s or (len(s) <= 32 and " ".join(s.split()).lower() in _PLACEHOLDERS):
        return True
    # Check placeholder prefixes without unwrapping inline backtick code spans (e.g. `` `TODO` ``).
    pref = stripped.lstrip(" \t\r\n*_([\"'")
    return _PLACEHOLDER_PREFIX_RE.match(pref) is not None


def is_placeholder(answer: str) -> bool:
    """True when `answer` (or payload after leading status/informal tags) is empty or placeholder."""
    if _is_bare_placeholder(answer):
        return True
    pos, matched = 0, False
    while True:
        nxt = None
        for pat in (_STATUS_RE, _INFORMAL_RE):
            if (end := _strip_status_from(answer, pos, pat)) is not None and end > pos:
                nxt = end
                break
        if nxt is None:
            break
        pos, matched = nxt, True
    return _is_bare_placeholder(answer[pos:]) if matched else False


def has_status_tag(answer: str) -> bool:
    """True when `answer` starts with a template status word (`STATUS_TAGS`)."""
    return _strip_status_from(answer, 0, _STATUS_RE) is not None


def _extract_items(lines: list[str], start: int) -> tuple[dict[str, tuple[str, list[str]]], bool]:
    raw: dict[str, tuple[str, list[str]]] = {}
    cur: list[str] | None = None
    saw_blank = other = False
    n = len(lines)
    for idx in range(start, n):
        line = lines[idx]
        if not line.strip():
            saw_blank = True
        elif _is_header(line) or _is_hr(line) or _match_receipt_header(line) is not None:
            break
        elif _ATX_RE.match(line):
            other = other or (not raw and bool(_Q_TAG_RE.search(line.upper())))
            break
        elif (
            idx + 1 < n
            and not line.startswith(("  ", "\t"))
            and not _BULLET_RE.match(line)
            and _is_setext_underline(lines[idx + 1])
        ):
            other = other or (not raw and bool(_Q_TAG_RE.search(line.upper())))
            break
        elif (item := _match_q_item(line)) is not None:
            cur, saw_blank = [], False
            raw[item.group("tag").upper()] = (item.group("rest"), cur)
        elif line.startswith(("  ", "\t")):
            if cur is not None:
                cur.append(line)
            else:
                other = other or not _is_bare_placeholder(line)
            saw_blank = False
        elif _BULLET_RE.match(line):
            cur, saw_blank = None, False
            other = other or (not raw and not _is_bare_placeholder(line))
        elif cur is not None and not saw_blank:
            cur.append(line)
        elif raw:
            break
        else:
            other, saw_blank = other or not _is_bare_placeholder(line), False
    return raw, other


def _has_other_layout(cleaned: str) -> bool:
    if _OTHER_QP_RE.search(cleaned):
        return True
    seen: set[str] = set()
    for m in _Q_TAG_RE.finditer(cleaned):
        seen.add(m.group(0))
        if len(seen) >= 2:
            return True
    return False


def _match_receipt_header(line: str) -> str | None:
    """Return the header trailing text if `line` is a column-0 `cslib-check receipt:` header."""
    if not line or line[0] in " \t":
        return None
    s = line.rstrip(" \t")
    if (atx := _ATX_RE.match(s)) is not None:
        s = _ATX_CLOSE_RE.sub("", s[atx.end():])
    m = _RECEIPT_HDR_RE.match(s)
    return m.group("rest").strip() if m is not None else None


def _parse_pr_receipt(
    lines: list[str],
    *,
    expected_head: str | None = None,
) -> tuple[bool, bool, tuple[str, ...]]:
    """Inspect the newest `cslib-check receipt:` block in `lines`.

    Returns `(found, valid, errors)`. A receipt is valid only for strict signature-preserving
    refactors on a clean commit SHA (matching `expected_head` when provided).
    """
    last_idx: int | None = None
    last_rest = ""
    for idx in range(len(lines) - 1, -1, -1):
        rest = _match_receipt_header(lines[idx])
        if rest is not None:
            last_idx = idx
            last_rest = rest
            break
    if last_idx is None:
        return False, False, ()

    errors: list[str] = []
    head_matches = _RECEIPT_HEAD_FIELD_RE.findall(last_rest)
    base_matches = _RECEIPT_BASE_FIELD_RE.findall(last_rest)
    changed_matches = _RECEIPT_CHANGED_FIELD_RE.findall(last_rest)

    if len(head_matches) != 1:
        errors.append("receipt header must contain exactly one `head=<sha>`")
    else:
        head_val = head_matches[0].strip("`*_,;")
        if head_val.lower().endswith("-dirty"):
            errors.append(f"receipt `head={head_val}` was generated from a dirty working tree")
        elif not _HEX_SHA_RE.fullmatch(head_val):
            errors.append(f"receipt `head={head_val}` is not a valid commit SHA")
        elif expected_head is not None:
            exp = expected_head.strip().lower()
            got = head_val.lower()
            if not _HEX_SHA_RE.fullmatch(exp):
                errors.append(f"expected PR head `{expected_head}` is not a valid commit SHA")
            elif not (exp.startswith(got) or got.startswith(exp)):
                errors.append(
                    f"receipt `head={head_val}` does not match current PR head `{exp[:12]}`"
                )

    if len(base_matches) != 1 or not _HEX_SHA_RE.fullmatch(base_matches[0].strip("`*_,;")):
        errors.append("receipt header must contain exactly one valid `base=<sha>`")
    if len(changed_matches) != 1:
        errors.append("receipt header must contain exactly one numeric `changed=<N>`")
    else:
        changed_val = changed_matches[0].strip("`*_,;")
        if not changed_val.isdigit() or int(changed_val) < 1:
            errors.append("receipt header `changed=<N>` must be a positive integer")

    fields: dict[str, str] = {}
    duplicate_keys: set[str] = set()
    saw_item = False
    for idx in range(last_idx + 1, len(lines)):
        line = lines[idx]
        if not line.strip():
            if saw_item:
                break
            continue
        if _is_header(line) or _is_hr(line) or _ATX_RE.match(line) or _match_receipt_header(line) is not None:
            break
        bul = _BULLET_RE.match(line)
        if bul is None:
            break
        saw_item = True
        payload = line[bul.end():].strip()
        for segment in payload.split("|"):
            seg = segment.strip()
            if not seg:
                continue
            kv = _RECEIPT_KV_RE.match(seg)
            if kv is not None:
                k = kv.group("key").lower()
                if k in fields:
                    duplicate_keys.add(k)
                else:
                    fields[k] = kv.group("val").strip()

    for dup_key in sorted(duplicate_keys):
        errors.append(f"receipt contains duplicate `{dup_key}` field")

    for key in RECEIPT_KEYS:
        val = fields.get(key)
        if not val:
            errors.append(f"receipt missing `{key}` field")
            continue
        if _is_bare_placeholder(val):
            errors.append(f"receipt `{key}` contains placeholder text")
            continue
        sm = _RECEIPT_STATUS_RE.match(val)
        if sm is None:
            errors.append(f"receipt `{key}` has unrecognized status `{val}`")
            continue
        status = sm.group("status").upper()
        tail = sm.group("tail").strip()
        if not tail or _is_bare_placeholder(tail):
            errors.append(f"receipt `{key}` missing detail summary")
            continue
        if key == "sig_unchanged":
            lower_tail = tail.lower()
            if status != "PASS":
                errors.append(f"receipt `sig_unchanged` must be `PASS` (got `{status}`)")
            elif (
                not _STRICT_SIG_RE.match(tail)
                or _ZERO_MODULES_RE.search(tail)
                or _ADDED_COUNT_RE.search(tail)
                or any(tok in lower_tail for tok in _DISALLOWED_SIG_TOKENS)
            ):
                errors.append(
                    "receipt `sig_unchanged` must certify strict mode on >=1 module "
                    "(`PASS (strict, N module(s), ...)`)"
                )
        elif key == "proof_lengths":
            if status not in ("PASS", "WARN"):
                errors.append(f"receipt `proof_lengths` must be `PASS` or `WARN` (got `{status}`)")
        else:
            if status != "PASS":
                errors.append(f"receipt `{key}` must be `PASS` (got `{status}`)")

    return True, not errors, tuple(errors)


def check_body(body: str, *, expected_head: str | None = None) -> Report:
    """Inspect a Markdown PR description for its newest `Quality pass:` or `cslib-check` receipt."""
    cleaned = strip_fences_and_comments(body)
    lines = cleaned.splitlines()
    next_nonblank_item = False
    last_hdr: int | None = None
    body_start = 0
    for i in range(len(lines) - 1, -1, -1):
        line = lines[i]
        is_setext = (
            i + 1 < len(lines)
            and _is_setext_underline(lines[i + 1])
            and not _ATX_RE.match(line)
        )
        if _is_header(line, allow_colonless_plain=next_nonblank_item or is_setext):
            last_hdr = i
            body_start = i + 2 if is_setext else i + 1
            break
        if line.strip():
            next_nonblank_item = _match_q_item(line) is not None

    receipt_found, receipt_valid, receipt_errors = _parse_pr_receipt(
        lines, expected_head=expected_head
    )

    if last_hdr is None:
        if receipt_valid:
            return Report(False, False, (), (), (), pr_receipt=True)
        if _has_other_layout(cleaned):
            return Report(False, True, (), (), ())
        if receipt_found:
            return Report(True, False, ITEMS, (), (), pr_receipt=False, receipt_errors=receipt_errors)
        return Report(True, False, ITEMS, (), ())
    raw, other = _extract_items(lines, body_start)
    if not raw and other:
        if receipt_valid:
            return Report(False, False, (), (), (), pr_receipt=True)
        return Report(False, True, (), (), ())
    missing, placeholders, missing_status = [], [], []
    for tag in ITEMS:
        if tag not in raw:
            missing.append(tag)
        elif is_placeholder(ans := _combine_answer(*raw[tag])):
            placeholders.append(tag)
        elif not has_status_tag(ans):
            missing_status.append(tag)
    # If the PR leaves only unfilled template placeholders (or omits Q1–Q5) and supplies a valid
    # strict `cslib-check receipt:`, accept the machine-verified refactor receipt cleanly.
    if missing or placeholders:
        if receipt_valid:
            return Report(False, False, (), (), (), pr_receipt=True)
        if receipt_found:
            return Report(
                False,
                False,
                tuple(missing),
                tuple(placeholders),
                tuple(missing_status),
                pr_receipt=False,
                receipt_errors=receipt_errors,
            )
    return Report(False, False, tuple(missing), tuple(placeholders), tuple(missing_status))


def format_markdown(report: Report) -> str:
    """Render an advisory Markdown summary for a non-clean `Report`."""
    tags = "`, `".join(STATUS_TAGS)
    lines = [f"### {TITLE} (advisory)", ""]
    if report.missing_block:
        if report.receipt_errors:
            lines.append(
                "Found a `cslib-check receipt:` block, but it does not qualify as a strict "
                "signature-preserving refactor receipt (and no `Quality pass:` block was found):"
            )
            for err in report.receipt_errors:
                lines.append(f"- {err}.")
            lines.append(
                "- Either rerun `python3 -B scripts/cslib_check.py --pr-receipt --sig-before-lib-dir "
                "<base_lib>` on a clean commit, or fill out `Quality pass:` (`Q1`–`Q5`)."
            )
        else:
            lines.append("No `Quality pass:` (`Q1`–`Q5`) block was found in the PR description "
                         "for this post-`#10911` library PR.")
    elif report.format_advisory:
        lines += [
            "Format advisory: this PR description mentions `Quality pass` / `Q1`–`Q5` in a layout "
            "outside the recognized PR template form, so item-level checks were skipped (review "
            "manually).", "",
            "Recognized form: a column-0 standalone `Quality pass:` line (or colonless "
            "`Quality pass` directly followed by a `Q1`–`Q5` list line, or ATX `#`–`######` "
            "`Quality pass[:]` heading, optionally wrapped in `**` or `` ` ``), followed by "
            "column-0 `- Q1`–`- Q5` (or `* Q1`–`* Q5`) list lines, wrapped continuation lines, "
            f"and leading status tags (`{tags}`).",
        ]
    else:
        for label, items in (("Missing items", report.missing_items),
                             ("Empty or placeholder items", report.placeholder_items)):
            if items:
                lines.append(f"- {label}: " + ", ".join(f"`{t}`" for t in items) + ".")
        if report.missing_status_items:
            joined = ", ".join(f"`{t}`" for t in report.missing_status_items)
            lines.append(f"- Template status tag (`{tags}`) not found at the start of: {joined} "
                         "(gentle reminder per `.github/pull_request_template.md`).")
        if report.receipt_errors:
            lines.append("")
            lines.append(
                "An accompanying `cslib-check receipt:` block was also found, but it does not "
                "qualify as a strict signature-preserving refactor receipt:"
            )
            for err in report.receipt_errors:
                lines.append(f"- {err}.")
            lines.append(
                "- Either rerun `python3 -B scripts/cslib_check.py --pr-receipt --sig-before-lib-dir "
                "<base_lib>` on a clean commit, or complete `Quality pass:` (`Q1`–`Q5`)."
            )
    lines += [
        "", "The repository's author-review requirement (`policy/review.md`, `#review-cycle`) "
        "still applies to every accepted format (reviewers judge non-template layouts directly). "
        "Only `pull_request.body` at this workflow run was checked (`pull_request` triggers "
        "default to `opened`, `synchronize`, and `reopened`, not description edits or comments); "
        "the snapshot can miss a complete, current `Quality pass:` supplied by the PR author "
        "in a newer edit or comment. See `.github/pull_request_template.md` and "
        "`scripts/check_quality_pass.py`.",
    ]
    return "\n".join(lines) + "\n"


def format_notice_line(report: Report) -> str:
    """Format a single-line GitHub Actions `::notice` message."""
    if report.missing_block:
        if report.receipt_errors:
            detail = (
                "Invalid `cslib-check receipt:` (" + "; ".join(report.receipt_errors)
                + ") and no `Quality pass:` (Q1–Q5) block found"
            )
        else:
            detail = "No `Quality pass:` (Q1–Q5) block found in PR description"
    elif report.format_advisory:
        detail = ("Non-template `Quality pass` layout detected (item checks skipped; "
                  "use standalone `Quality pass:` with `- Q1`..`- Q5` list lines)")
    else:
        parts = [f"{lbl} {', '.join(xs)}" for lbl, xs in (
            ("missing", report.missing_items),
            ("empty/placeholder", report.placeholder_items),
            ("no leading template status tag on", report.missing_status_items),
        ) if xs]
        if report.receipt_errors:
            parts.append(
                "accompanying `cslib-check receipt:` invalid ("
                + "; ".join(report.receipt_errors)
                + ")"
            )
        detail = "; ".join(parts)
    return (f"{detail}. Advisory only (author-review requirement in policy/review.md applies to "
            "every accepted format; the description snapshot can miss a complete, current "
            "Quality pass supplied by the author in an edit or comment). See the job summary.")


def _pr_has_library_file(pr: int, data: dict[str, object], root: Path) -> bool:
    raw_files = data.get("files")
    files = [
        f.get("path", "") for f in raw_files
        if isinstance(f, dict) and isinstance(f.get("path"), str)
    ] if isinstance(raw_files, list) else []
    if any(is_library_path(p) for p in files):
        return True
    changed_total = data.get("changedFiles")
    if len(files) >= 100 or (isinstance(changed_total, int) and changed_total > len(files)):
        paged = subprocess.run(
            ["gh", "api", "--paginate", f"repos/{{owner}}/{{repo}}/pulls/{pr}/files?per_page=100",
             "--jq", ".[].filename"],
            cwd=root, capture_output=True, text=True, check=True,
        )
        return any(is_library_path(p) for p in paged.stdout.splitlines())
    return False


def _load_input(args: argparse.Namespace, root: Path) -> tuple[str, str | None, bool, str | None]:
    if args.pr is not None:
        res = subprocess.run(
            ["gh", "pr", "view", str(args.pr), "--json",
             "createdAt,body,files,changedFiles,headRefOid"],
            cwd=root, capture_output=True, text=True, check=True,
        )
        data = json.loads(res.stdout)
        head_sha = args.head if args.head is not None else data.get("headRefOid")
        return (data.get("body") or "",
                args.created_at if args.created_at is not None else data.get("createdAt"),
                _pr_has_library_file(args.pr, data, root),
                head_sha if isinstance(head_sha, str) and head_sha else None)
    if args.event is not None:
        pr = json.loads(Path(args.event).read_text(encoding="utf-8")).get("pull_request") or {}
        event_head = (pr.get("head") or {}).get("sha") if isinstance(pr.get("head"), dict) else None
        head_sha = args.head if args.head is not None else event_head
        return (pr.get("body") or "",
                args.created_at if args.created_at is not None else pr.get("created_at"),
                bool(changed_library_files(root, args.base or "origin/main")),
                head_sha if isinstance(head_sha, str) and head_sha else None)
    body = sys.stdin.read() if args.file == "-" else Path(args.file).read_text(encoding="utf-8")
    return (body, args.created_at,
            (bool(changed_library_files(root, args.base)) if args.base else True),
            args.head)


def main(argv: list[str] | None = None, root: Path = ROOT) -> int:
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    src = p.add_mutually_exclusive_group(required=True)
    src.add_argument("--pr", type=int, help="check this pull request (uses `gh`)")
    src.add_argument("--file", help="check this Markdown file (`-` for standard input)")
    src.add_argument("--event", help="check the GitHub `pull_request` event JSON at this path")
    p.add_argument("--base", help="base ref for library diff (`--event` defaults to origin/main)")
    p.add_argument("--head", help="optional expected PR head SHA for verifying `cslib-check receipt:`")
    p.add_argument("--root", type=Path, default=root, help="repository root")
    p.add_argument("--created-at", help="override PR creation timestamp (ISO-8601 UTC)")
    p.add_argument("--cutoff", default=TEMPLATE_CUTOFF, help=f"cutoff (default: {TEMPLATE_CUTOFF})")
    p.add_argument("--github", action="store_true", help="emit ::notice and $GITHUB_STEP_SUMMARY")
    p.add_argument("--strict", action="store_true",
                   help="exit 1 only on missing block/item or placeholder "
                        "(format advisories and missing status tags exit 0)")
    args = p.parse_args(argv)
    try:
        body, created_at, is_lib, expected_head = _load_input(args, args.root.resolve())
        if not is_lib or (created_at and not is_post_cutoff(created_at, args.cutoff)):
            return 0
    except (subprocess.SubprocessError, OSError, UnicodeDecodeError, ValueError) as err:
        if args.strict:
            raise SystemExit(f"Quality pass check failed: {err}") from err
        print(f"Quality pass check skipped: {err}")
        return 0
    report = check_body(body, expected_head=expected_head)
    if not report.needs_notice:
        if report.pr_receipt:
            print("Quality pass: valid strict `cslib-check receipt:` accepted.")
        else:
            print("Quality pass: Q1–Q5 present with template status tags.")
        return 0
    text = format_markdown(report)
    print(text, end="")
    if args.github:
        print(f"::notice title={TITLE}::{escape(format_notice_line(report))}")
        if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
            with Path(summary).open("a", encoding="utf-8") as handle:
                handle.write("\n" + text)
    return 1 if args.strict and report.has_findings else 0


if __name__ == "__main__":
    raise SystemExit(main())
