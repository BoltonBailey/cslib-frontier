#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Build the interactive crypto assumption -> primitive -> protocol -> standard reduction graph.

Usage:
  python3 tools/viz/crypto_graph.py --out DIR [--repo DIR] [--repo-url URL]

Parses real repository metadata with Python 3.11+ standard library only (reusing shared
`tools/viz/repo_meta.py`, `tools/viz/history.py`, and `tools/_md_links.py` helpers):
  - manual/programs-crypto-and-probability/assumptions.md
  - scripts/reduction_witnesses_baseline.json
  - CslibFrontierResults/Entries.lean and CslibFrontierResults/Entries/*.lean
  - CslibFrontier/Crypto/**/*.lean
  - CslibFrontierTests/Crypto/**/*.lean

Emits a deterministic, CSP-safe `crypto-graph.html` page matching the `tools/viz/pages.py`
embedded-JSON shell and theme tokens, alongside `crypto-graph.js`, `viz.css`, and `viz.js`.
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
import datetime as dt
import html
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TOOLS_DIR = HERE.parent
for _p in (str(HERE), str(TOOLS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from _md_links import iter_md_links  # noqa: E402
import history as h  # noqa: E402
import repo_meta  # noqa: E402

ASSETS = HERE / "site"
DEFAULT_REPO_URL = "https://github.com/cslib-community/cslib-frontier"
SITE_AREAS = [*h.AREAS, h.OTHER]

TIER_ORDER = {
    "assumption": 0,
    "primitive": 1,
    "protocol": 2,
    "standard": 3,
}

# Umbrella subdirectories whose children represent distinct cryptographic constructions.
_UMBRELLA_SUB = {
    ("Computational", "Encryption"),
    ("Computational", "Homomorphic"),
    ("Computational", "LWE"),
    ("Computational", "RLWE"),
    ("Computational", "SIS"),
    ("Computational", "Pairing"),
    ("Primitives", "Hash"),
    ("Primitives", "BlockCipher"),
    ("Protocols", "KEM"),
    ("Protocols", "OPRF"),
    ("Protocols", "PAKE"),
    ("Protocols", "PKE"),
    ("Protocols", "Cipher"),
    ("Protocols", "MAC"),
    ("Protocols", "MPC"),
    ("Protocols", "PIR"),
    ("Protocols", "SecretSharing"),
    ("Protocols", "Threshold"),
}

_SUPPORT_STEMS = {
    "Basic", "Concrete", "Security", "Core", "Defs", "Def", "Util", "Utils",
    "Helper", "Helpers", "Encoding", "Encodings", "Word", "Words", "Uniform",
    "Bridge", "Lemmas", "Params", "Parameters", "PolyTime", "Asymptotic",
    "Main", "Common", "Setup", "Scheme", "Types", "Norm", "Init", "Bounds",
}

# Standard / RFC / FIPS / NIST / BIP specifications recognized strictly from component paths
# or primary module headings (preventing incidental prose mentions from misclassifying helpers).
_STANDARD_SPECS: tuple[tuple[re.Pattern[str], str, str], ...] = (
    (re.compile(r"\b(?:MLDSA|FIPS[\s-]*204|NISTFIPS204|ML-?DSA)\b", re.I), "FIPS 204", "ML-DSA (FIPS 204)"),
    (re.compile(r"\b(?:MLKEM|FIPS[\s-]*203|NISTFIPS203|ML-?KEM)\b", re.I), "FIPS 203", "ML-KEM (FIPS 203)"),
    (re.compile(r"\b(?:SLHDSA|FIPS[\s-]*205|NISTFIPS205|SLH-?DSA)\b", re.I), "FIPS 205", "SLH-DSA (FIPS 205)"),
    (re.compile(r"\b(?:Falcon|FIPS[\s-]*206|FN-?DSA)\b", re.I), "FIPS 206", "FN-DSA / Falcon (FIPS 206)"),
    (re.compile(r"\b(?:Keccak|SHAKE\s*128|SHAKE\s*256|SHA-?3|FIPS[\s-]*202|NISTFIPS202)\b", re.I), "FIPS 202", "SHA-3 / Keccak (FIPS 202)"),
    (re.compile(r"\b(?:HMAC|FIPS[\s-]*198(?:-\d)?|RFC[\s-]*2104|RFC[\s-]*4231)\b", re.I), "FIPS 198 / RFC 2104", "HMAC (FIPS 198)"),
    (re.compile(r"\b(?:MGF1|PKCS#1|RFC[\s-]*8017)\b", re.I), "RFC 8017", "PKCS #1 / MGF1 (RFC 8017)"),
    (re.compile(r"\b(?:SHA2|SHA-?256|FIPS[\s-]*180(?:-\d)?|NISTFIPS1804)\b", re.I), "FIPS 180", "SHA-2 (FIPS 180)"),
    (re.compile(r"\b(?:AES|FIPS[\s-]*197)\b"), "FIPS 197", "AES (FIPS 197)"),
    (re.compile(r"\b(?:GHASH|AES-?GCM|SP[\s-]*800-38D)\b", re.I), "NIST SP 800-38D", "GHASH / GCM (SP 800-38D)"),
    (re.compile(r"\b(?:CMAC|SP[\s-]*800-38B)\b", re.I), "NIST SP 800-38B", "CMAC (SP 800-38B)"),
    (re.compile(r"\b(?:RFC9497|RFC[\s-]*9497|UCPOPRF|UCVOPRF)\b", re.I), "RFC 9497", "OPRF / VOPRF (RFC 9497)"),
    (re.compile(r"\b(?:FROST|RFC[\s-]*9591)\b"), "RFC 9591", "FROST (RFC 9591)"),
    (re.compile(r"\b(?:DHKEM|DH-KEM|HPKE|RFC[\s-]*9180)\b", re.I), "RFC 9180", "HPKE / DH-KEM (RFC 9180)"),
    (re.compile(r"\b(?:OPAQUE|RFC[\s-]*9807)\b"), "RFC 9807", "OPAQUE (RFC 9807)"),
    (re.compile(r"\b(?:CPace)\b"), "IETF CFRG CPace", "CPace PAKE"),
    (re.compile(r"\b(?:PQPAKE)\b"), "IETF PQ-PAKE", "PQ-PAKE"),
    (re.compile(r"\b(?:HQC)\b"), "NIST PQC HQC", "HQC (NIST PQC)"),
    (re.compile(r"\b(?:MuSig|BIP[\s-]*0?327)\b", re.I), "BIP-327", "MuSig2 (BIP-327)"),
    (re.compile(r"\b(?:HDWallet|BIP[\s-]*0?32)\b", re.I), "BIP-32", "HD Wallet (BIP-32)"),
    (re.compile(r"\b(?:AnonymousToken|AnonymousCreditToken|Privacy\s*Pass|RFC[\s-]*957[68])\b", re.I), "RFC 9576/9578", "Anonymous Tokens / Privacy Pass"),
    (re.compile(r"\b(?:C2SP)\b"), "C2SP", "C2SP"),
)

# Computational families that are full cryptosystems / protocols rather than low-level primitives.
_COMPUTATIONAL_PROTOCOL_MARKERS = {
    "AdaptorSig", "AuthenticatedKeyExchange", "BBGHIBE", "BBSPlusSig", "BBSSig", "BGN",
    "BGWBroadcastEnc", "BellareMicaliOT", "Benaloh", "BlumGoldwasser", "BonehBoyenIBE",
    "BonehBoyenSig", "BonehFranklinIBE", "BulletproofIPA", "BulletproofRange",
    "CamenischLysyanskayaSig", "ChaumBlindRSA", "ChaumPedersenProtocol", "ChouOrlandiOT",
    "CocksIBE", "CramerShoup", "DamgardJurik", "DesignatedVerifierSig", "DodisYampolskiyVRF",
    "ElGamal", "EqualPlaintextsProtocol", "FROST", "Falcon", "GMW", "GPVIBE", "GPVSignature",
    "GoldwasserMicali", "HQC", "KeyExchange", "Kilian", "KurosawaDesmedt", "LinearEncryption",
    "LinearHomomorphicSig", "LinearSigmaProtocol", "LinkableRingSig", "LogUp", "MLDSA",
    "MasseyOmura", "MerkleSignature", "NaccacheStern", "NybergRueppelSig", "ObliviousPolyEval",
    "OkamotoUchiyama", "Paillier", "PartiallyBlindSig", "PietrzakVDF", "PointchevalSandersSig",
    "ProxyReEncryption", "ProxySignature", "RSASignature", "SakaiKasaharaIBE", "SchnorrNIZK",
    "SchnorrProofOfKnowledge", "SchnorrSignature", "ShamirIBS", "Signcryption", "SNOVA",
    "ThresholdElGamal", "ThresholdRSA", "TreeSignature", "UndeniableSig",
    "VerifiablyEncryptedSig", "WatersIBE", "WatersSig", "ZeroKnowledge",
    "BFV", "BGV", "CKKS", "TFHE", "ThresholdFHE", "Regev", "DualRegev", "BLS", "BGLS", "BDN",
    "KZG", "KEMDEM", "Hybrid",
}

_GENERIC_ASSUMPTION_LEAVES = {
    "Secure", "Hard", "Valid", "Correct", "Sound", "Consistent", "Binding", "Hiding",
    "INDCPA", "INDCCA", "EUFCMA", "SUFCMA", "Unforgeable", "Private", "Privacy",
    "Indistinguishable", "IndistinguishableWithin", "Negligible", "CollisionResistant",
    "OneWay", "Pseudorandom", "ZeroKnowledge", "Complete", "Extractable", "Simulatable",
    "Weak", "Strong", "Exact", "Adaptive", "Selective",
}

# Pure namespace segments (not receiver structure types for Lean dot-notation `x.Leaf`).
_NAMESPACE_OWNERS = {
    "Crypto", "Computational", "Primitives", "Protocols", "Encryption", "Game",
    "Hash", "MAC", "Signature", "Commitment", "KEM", "PKE", "OPRF", "PAKE",
    "MPC", "UC", "PIR", "OT", "SecretSharing", "Threshold", "AnonymousToken",
    "MLDSA", "HQC", "Garbling", "Quantum", "NativeQuantum", "Nonuniform",
    "KeyDerivation", "FujisakiOkamoto", "ROMSignature", "SigmaProtocol",
    "Switch", "ACT", "ACTMQ", "Unlinkability", "BGN", "Benaloh", "OkamotoUchiyama",
    "ProxyReEncryption", "LinearEncryption", "BonehBoyenSig", "CamenischLysyanskayaSig",
    "PointchevalSandersSig", "BGWBroadcastEnc", "OneWay", "PseudorandomFunction",
}

_LEAN_IMPORT_RE = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.']+)", re.M)
_THM_HEAD_RE = re.compile(
    r"^(?:@\[[^\]\n]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|scoped|local)\s+)*"
    r"(?:theorem|lemma)\s+(?:«([^»]+)»|([A-Za-z_][\w.'₀-₉⁰-⁹ₐ-ₜ!?]*))"
)
_NEXT_DECL_RE = re.compile(
    r"(?:@\[|(?:private|protected|public|noncomputable|scoped|local)\b|"
    r"(?:theorem|lemma|def|abbrev|opaque|structure|inductive|class|instance|namespace|section|end)\b)"
)
# Strictly probabilistic PPT efficiency certificate head predicates (distinct from deterministic
# polynomial-time bounds like `ComputableInPolyTime`, tracked separately as `polyTimeModules`).
_PPT_CERT_HEAD_RE = re.compile(
    r"^(?:[\w.']*\.)?(?:IsPPT(?!Test\b)|IsOraclePPT|IsTidyOraclePPT)[\w']*"
)
_DET_POLYTIME_HEAD_RE = re.compile(
    r"^(?:[\w.']*\.)?(?:ComputableIn|ComputableTidilyIn|IsPolyTime|IsEfficient|Efficient)[\w']*"
)
_BINDER_RE = re.compile(
    r"[({\[]([A-Za-z_][A-Za-z0-9_']*(?:\s+[A-Za-z_][A-Za-z0-9_']*)*)\s*:\s*([A-Za-z_][A-Za-z0-9_.']*)"
)
_VARIABLE_LINE_RE = re.compile(r"^variable\b[^\n]*", re.M)
_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*")
_WORD_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_CODE_SPAN_RE = re.compile(r"`([^`]+)`")

_VECTOR_NAME_RE = re.compile(
    r"(?:vector|kat|wycheproof|fixture|fips|rfc|nist|keccak|hmac|sha2|aes|ghash|slhdsa|mldsa|mlkem|hqc|falcon)",
    re.I,
)
_VECTOR_TEXT_RE = re.compile(
    r"(?:test\s*vector|known[- ]answer|\bKAT\b|wycheproof|\bCAVP\b|\bACVP\b|"
    r"official\s+[^\n]{0,40}example|FIPS\s*(?:180|197|198|202|203|204|205|206)|"
    r"RFC\s*(?:2104|4231|8017|9180|9497|9576|9578|9591|9807)|BIP[- ]?(?:32|327)|"
    r"SP\s*800-38[BD]|checked\s+fixture)",
    re.I,
)
_DECIDE_RE = re.compile(r"(?:\bby\s+(?:native_)?decide\b|#guard\b|:=\s*rfl\b|0x[0-9A-Fa-f]{2,})")
_SECURITY_TEST_RE = re.compile(
    r"(?:security|nonvacuity|attack|forger|forge|indcpa|indcca|eufcma|sufcma|unforge|"
    r"not_[a-zA-Z0-9_]+_const|broken|counterexample|soundness)",
    re.I,
)


def _truncate(text: str, limit: int) -> str:
    if len(text) <= limit:
        return text
    return text[: limit - 1].rstrip(" ,;:") + "…"


def _strip_lean_comments(text: str) -> str:
    """Strip `--` line comments and nested `/- ... -/` block comments while preserving newlines."""
    out: list[str] = []
    i, n = 0, len(text)
    block = 0
    in_str = False
    while i < n:
        ch = text[i]
        if block > 0:
            if text.startswith("/-", i):
                block += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                block -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append(text[i : i + 2])
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append(ch)
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
        if text.startswith("--", i):
            nl = text.find("\n", i)
            if nl < 0:
                break
            out.append("\n")
            i = nl + 1
            continue
        if text.startswith("/-", i):
            block = 1
            out.append("  ")
            i += 2
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _split_type_hypotheses_and_conclusion(type_expr: str) -> tuple[str, str]:
    """Split a Lean type expression at top-level `∀ ...,` / `→` into `(type_hyps, conclusion)`.

    The returned `conclusion` is empty when the tail has top-level `↔`, `=`, or leading `¬`
    for certificate checks; callers needing raw tail text can inspect `raw_tail` via
    `_split_signature_parts`.
    """
    s = type_expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        balanced = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    balanced = False
                    break
        if balanced and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    paren = brack = brace = angle = 0
    in_str = False
    in_forall = False
    last_sep = 0
    i, n = 0, len(s)
    while i < n:
        ch = s[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "(":
            paren += 1
        elif ch == ")":
            paren = max(0, paren - 1)
        elif ch == "[":
            brack += 1
        elif ch == "]":
            brack = max(0, brack - 1)
        elif ch == "{":
            brace += 1
        elif ch == "}":
            brace = max(0, brace - 1)
        elif ch == "⟨":
            angle += 1
        elif ch == "⟩":
            angle = max(0, angle - 1)
        elif paren == 0 and brack == 0 and brace == 0 and angle == 0:
            if ch == "∀" or (
                s.startswith("forall", i)
                and (i == 0 or not (s[i - 1].isalnum() or s[i - 1] == "_"))
                and (i + 6 >= n or not (s[i + 6].isalnum() or s[i + 6] == "_"))
            ):
                in_forall = True
            elif in_forall and ch == ",":
                in_forall = False
                last_sep = i + 1
            elif ch == "→":
                last_sep = i + 1
            elif s.startswith("->", i):
                last_sep = i + 2
                i += 2
                continue
        i += 1
    return s[:last_sep], s[last_sep:].strip()


def _is_atomic_conclusion(tail: str) -> bool:
    """Return False when `tail` has top-level `↔`, `=`, `<->`, or leading `¬`."""
    if not tail or tail.startswith("¬"):
        return False
    paren = brack = brace = angle = 0
    in_str = False
    for idx, ch in enumerate(tail):
        if in_str:
            if ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
            continue
        if ch == "(":
            paren += 1
        elif ch == ")":
            paren = max(0, paren - 1)
        elif ch == "[":
            brack += 1
        elif ch == "]":
            brack = max(0, brack - 1)
        elif ch == "{":
            brace += 1
        elif ch == "}":
            brace = max(0, brace - 1)
        elif ch == "⟨":
            angle += 1
        elif ch == "⟩":
            angle = max(0, angle - 1)
        elif paren == 0 and brack == 0 and brace == 0 and angle == 0:
            if ch in ("↔", "=") or tail.startswith("<->", idx):
                return False
    return True


def _extract_theorem_signatures(clean_text: str) -> list[tuple[str, str, str]]:
    """Return `(name, hypotheses_text, conclusion_text)` for top-level theorems/lemmas.

    `hypotheses_text` contains ONLY binders and type-level premises before the final
    conclusion (so proved security conclusions like `Encryption.KEMINDCPA` or `EUFCMA`
    are never misattributed as hardness assumptions).
    """
    out: list[tuple[str, str, str]] = []
    lines = clean_text.splitlines(keepends=True)
    offsets: list[int] = []
    pos = 0
    for ln in lines:
        offsets.append(pos)
        pos += len(ln)
    n = len(clean_text)
    for idx, ln in enumerate(lines):
        if not ln or ln[0] in (" ", "\t", "\n", "\r"):
            continue
        m = _THM_HEAD_RE.match(ln)
        if not m:
            continue
        name = (m.group(1) or m.group(2) or "").strip()
        start = offsets[idx]
        after_name = start + m.end()
        i = after_name
        limit = min(n, start + 6000)
        paren = brack = brace = angle = 0
        in_str = False
        colon_pos = -1
        end = limit
        while i < limit:
            ch = clean_text[i]
            if in_str:
                if ch == "\\" and i + 1 < limit:
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                i += 1
                continue
            if ch == '"':
                in_str = True
                i += 1
                continue
            if ch == "(":
                paren += 1
            elif ch == ")":
                paren = max(0, paren - 1)
            elif ch == "[":
                brack += 1
            elif ch == "]":
                brack = max(0, brack - 1)
            elif ch == "{":
                brace += 1
            elif ch == "}":
                brace = max(0, brace - 1)
            elif ch == "⟨":
                angle += 1
            elif ch == "⟩":
                angle = max(0, angle - 1)
            elif paren == 0 and brack == 0 and brace == 0 and angle == 0:
                if clean_text.startswith(":=", i):
                    end = i
                    break
                if (
                    ch == ":"
                    and colon_pos < 0
                    and not clean_text.startswith("::", i)
                    and (i == 0 or clean_text[i - 1] != ":")
                ):
                    colon_pos = i
                if (
                    clean_text.startswith("where", i)
                    and (i == 0 or not (clean_text[i - 1].isalnum() or clean_text[i - 1] == "_"))
                    and (i + 5 >= limit or not (clean_text[i + 5].isalnum() or clean_text[i + 5] == "_"))
                ):
                    end = i
                    break
                if (
                    clean_text.startswith("by", i)
                    and (i == 0 or not (clean_text[i - 1].isalnum() or clean_text[i - 1] == "_"))
                    and (i + 2 >= limit or not (clean_text[i + 2].isalnum() or clean_text[i + 2] == "_"))
                ):
                    end = i
                    break
                if ch == "\n" and i + 1 < limit and clean_text[i + 1] not in (" ", "\t", "\r", "\n", "|"):
                    if _NEXT_DECL_RE.match(clean_text, i + 1):
                        end = i
                        break
            i += 1
        if 0 <= colon_pos < end:
            binders = clean_text[after_name:colon_pos]
            type_hyps, concl = _split_type_hypotheses_and_conclusion(clean_text[colon_pos + 1 : end])
            hyps = f"{binders}\n{type_hyps}"
        else:
            hyps = clean_text[after_name:end]
            concl = ""
        out.append((name, hyps, concl))
    return out


def _extract_module_heading(text: str) -> str:
    """Return the first `# Heading` inside a module's opening `/-! ... -/` docstring."""
    start = text.find("/-!")
    if start < 0 or start > 4000:
        return ""
    i = start + 3
    depth = 1
    n = len(text)
    raw = ""
    while i < n and depth > 0:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif text.startswith("-/", i):
            depth -= 1
            if depth == 0:
                raw = text[start + 3 : i]
                break
            i += 2
        else:
            i += 1
    for ln in raw.strip().splitlines():
        s = ln.strip()
        if s.startswith("# "):
            return repo_meta._clean_md_inline(s[2:].strip())
    return ""


def parse_assumptions_inventory(repo_root: Path) -> list[dict]:
    """Parse `manual/programs-crypto-and-probability/assumptions.md` using shared `repo_meta` helpers."""
    rel_path = "manual/programs-crypto-and-probability/assumptions.md"
    path = repo_root / rel_path
    if not path.is_file():
        return []
    rows: list[dict] = []
    in_table = False
    section = ""
    for line_no, raw in enumerate(path.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
        stripped = raw.strip()
        if stripped.startswith("## "):
            section = stripped[3:].strip()
            in_table = False
            continue
        if not stripped.startswith("|"):
            in_table = False
            continue
        cols = repo_meta._md_cells(stripped)
        if len(cols) < 5:
            continue
        if cols[0] == "Assumption" and cols[1] == "Status":
            in_table = True
            continue
        if not in_table or set(cols[0]) <= {"-", ":", " "}:
            continue
        cm = _CODE_SPAN_RE.search(cols[0])
        if not cm:
            continue
        short = cm.group(1).strip()
        full = short if short.startswith("Cslib.") else f"Cslib.Crypto.{short}"
        status_raw = repo_meta._clean_md_inline(cols[1]).lower()
        status = (
            "standard" if "standard" in status_raw
            else "novel" if "novel" in status_raw
            else "vocabulary" if "vocabulary" in status_raw
            else status_raw or "standard"
        )
        status_pending = "status pending" in status_raw
        src_raw = cols[2]
        dev_raw = cols[3]
        src_clean = repo_meta._clean_md_inline(src_raw)
        row_lower = f"{src_raw} {dev_raw}".lower()
        has_unverified_marker = "locator not verified" in row_lower
        has_no_source_marker = any(
            p in row_lower for p in ("locator not verified", "no source definition", "not checked")
        )
        has_source = bool(src_clean and src_clean not in ("—", "-"))
        # Locator verification applies strictly to `standard` rows with a real source definition;
        # `novel` and `vocabulary` rows without an explicit unverified locator tag carry `None` (N/A).
        if status == "standard":
            loc_verified: bool | None = has_source and (not has_no_source_marker) and (not status_pending)
        elif has_unverified_marker or status_pending:
            loc_verified = False
        else:
            loc_verified = None

        bib_keys = list(dict.fromkeys(repo_meta._find_bracket_keys(src_raw)))
        ref_modules: list[str] = []
        for _, _, _, href in iter_md_links(dev_raw, allow_ws=False):
            norm = href.split("#", 1)[0]
            while norm.startswith("../"):
                norm = norm[3:]
            if norm.startswith("CslibFrontier/Crypto/") and norm.endswith(".lean"):
                sm = norm[:-5].replace("/", ".").removeprefix("CslibFrontier.")
                if sm not in ref_modules:
                    ref_modules.append(sm)
        nonvac_raw = cols[4]
        nonvac_files: list[str] = []
        for _, _, _, href in iter_md_links(nonvac_raw, allow_ws=False):
            norm = href.split("#", 1)[0]
            while norm.startswith("../"):
                norm = norm[3:]
            if norm.startswith("CslibFrontierTests/") and norm not in nonvac_files:
                nonvac_files.append(norm)
        nonvac_decls = [m.group(1).strip() for m in _CODE_SPAN_RE.finditer(nonvac_raw)]
        rows.append({
            "name": short,
            "full": full,
            "status": status,
            "statusPending": status_pending,
            "locatorVerified": loc_verified,
            "section": section,
            "source": _truncate(src_clean, 220),
            "bibKeys": bib_keys,
            "deviations": _truncate(repo_meta._clean_md_inline(dev_raw), 380),
            "referencedModules": ref_modules,
            "nonvacuityFile": nonvac_files[0] if nonvac_files else "",
            "nonvacuityFiles": nonvac_files,
            "nonvacuityDecl": ", ".join(nonvac_decls[:3]),
            "file": rel_path,
            "line": line_no,
        })
    return rows


def parse_reduction_witnesses(repo_root: Path) -> dict[str, dict]:
    """Parse `scripts/reduction_witnesses_baseline.json` into normalized records."""
    path = repo_root / "scripts" / "reduction_witnesses_baseline.json"
    if not path.is_file():
        return {}
    try:
        raw = json.loads(path.read_text(encoding="utf-8", errors="replace"))
    except json.JSONDecodeError:
        return {}
    if not isinstance(raw, dict):
        return {}
    out: dict[str, dict] = {}
    for decl in sorted(raw):
        info = raw[decl]
        if not isinstance(info, dict):
            continue
        mod_path = str(info.get("module", "") or "")
        eq_mod_path = str(info.get("equality_module", "") or "")
        out[decl] = {
            "declaration": decl,
            "kind": str(info.get("kind", "unmapped") or "unmapped"),
            "module": mod_path,
            "shortModule": _path_to_short_mod(mod_path),
            "equalityModule": eq_mod_path,
            "equalityShortModule": _path_to_short_mod(eq_mod_path),
            "program": str(info.get("program", "") or ""),
            "certificate": str(info.get("certificate", "") or ""),
            "equality": str(info.get("equality", "") or ""),
            "headline": str(info.get("headline", "") or ""),
            "scope": str(info.get("scope", "") or ""),
            "why": _truncate(str(info.get("why", "") or "").strip(), 420),
        }
    return out


def parse_crypto_results(repo_root: Path) -> list[dict]:
    """Extract crypto-related registered results via `repo_meta.scan_registry_sources`."""
    scanned = repo_meta.scan_registry_sources(repo_root)
    results: list[dict] = []
    for rid, rec in sorted(scanned.items()):
        rel = rec["registry_file"]
        is_aggregate = rel == "CslibFrontierResults/Entries.lean"
        topic = rec.get("topic", "") or ""
        theorems = list(rec.get("theorems", ()))
        corollaries = list(rec.get("corollaries", ()))
        crypto_imports = [
            m.removeprefix("CslibFrontier.")
            for m in rec.get("file_imports", ())
            if m.startswith("CslibFrontier.Crypto")
        ]
        is_crypto = (
            "crypto" in topic.lower()
            or any("Crypto" in t for t in theorems)
            or any("Crypto" in t for t in corollaries)
            or ((not is_aggregate) and bool(crypto_imports))
        )
        if not is_crypto:
            continue
        citations = list(dict.fromkeys(
            s["bib_key"] for s in rec.get("sources", ()) if s.get("bib_key")
        ))
        results.append({
            "id": rid,
            "title": _truncate(re.sub(r"\s+", " ", rec.get("title", "") or rid).strip(), 180),
            "topic": topic or "cryptography",
            "citations": citations,
            # Keep full theorem/corollary lists for component mapping; display slicing happens later.
            "theorems": theorems,
            "corollaries": corollaries,
            "fileImports": [] if is_aggregate else crypto_imports,
            "registryFile": rel,
            "registryLine": rec.get("registry_line", 0),
        })
    return results


def _path_to_short_mod(rel_path: str) -> str:
    if rel_path.startswith("CslibFrontier/") and rel_path.endswith(".lean"):
        return rel_path[len("CslibFrontier/") : -5].replace("/", ".")
    return ""


def component_key(short_mod: str) -> str:
    """Map a `Crypto.*` short module name deterministically to its semantic component key."""
    parts = short_mod.split(".")
    if len(parts) <= 2:
        return short_mod
    top, second = parts[1], parts[2]
    if top in ("Game", "Negligible"):
        return f"Crypto.{top}"
    if (top, second) == ("Protocols", "UC"):
        if len(parts) >= 5 and parts[3] == "Constructions":
            return f"Crypto.Protocols.UC.Constructions.{parts[4]}"
        if len(parts) >= 4 and parts[3] in ("Functionality", "Quantum"):
            return f"Crypto.Protocols.UC.{parts[3]}"
        return "Crypto.Protocols.UC"
    if (top, second) == ("Computational", "DiffieHellman") and len(parts) >= 4 and parts[3] == "GapCDH":
        return "Crypto.Computational.DiffieHellman.GapCDH"
    if (top, second) in _UMBRELLA_SUB and len(parts) >= 4:
        third = parts[3]
        if third in _SUPPORT_STEMS:
            return f"Crypto.{top}.{second}"
        return f"Crypto.{top}.{second}.{third}"
    return f"Crypto.{top}.{second}"


def _humanize_camel(name: str) -> str:
    """Turn CamelCase / acronym module identifiers into readable titles."""
    known = {
        "MLDSA": "ML-DSA", "MLKEM": "ML-KEM", "SLHDSA": "SLH-DSA", "HQC": "HQC",
        "RFC9497": "RFC 9497 OPRF", "FROST": "FROST", "CPace": "CPace", "PQPAKE": "PQ-PAKE",
        "AES": "AES", "SHA2": "SHA-2", "HMAC": "HMAC", "MGF1": "MGF1", "GHASH": "GHASH",
        "CMAC": "CMAC", "CBCMAC": "CBC-MAC", "CBCMode": "CBC Mode", "CTRMode": "CTR Mode",
        "OFBMode": "OFB Mode", "DiffieHellman": "Diffie–Hellman", "DiscreteLog": "Discrete Log",
        "OneWay": "One-Way Functions", "PseudorandomFunction": "PRF", "PseudorandomGenerator": "PRG",
        "PseudorandomPermutation": "PRP", "PRF": "PRF", "PRG": "PRG", "PRP": "PRP",
        "UHF": "Universal Hash", "OT": "Oblivious Transfer", "VOLE": "VOLE", "PIR": "PIR",
        "MPC": "MPC", "UC": "UC Framework", "KEM": "KEM", "PKE": "PKE", "OPRF": "OPRF",
        "PAKE": "PAKE", "LWE": "LWE", "RLWE": "Ring-LWE", "SIS": "SIS", "LWR": "LWR",
        "KZG": "KZG Commitments", "BLS": "BLS Signatures", "BGLS": "BGLS Aggregate Sig",
        "BDN": "BDN Multi-Sig", "DHKEM": "DH-KEM", "KEMDEM": "KEM/DEM Hybrid",
        "FujisakiOkamoto": "Fujisaki–Okamoto", "GoldreichLevin": "Goldreich–Levin",
        "MerkleDamgard": "Merkle–Damgård", "CarterWegman": "Carter–Wegman MAC",
        "CramerShoup": "Cramer–Shoup", "NaorYung": "Naor–Yung", "ElGamal": "ElGamal",
        "Paillier": "Paillier", "DamgardJurik": "Damgård–Jurik", "OkamotoUchiyama": "Okamoto–Uchiyama",
        "NaccacheStern": "Naccache–Stern", "GoldwasserMicali": "Goldwasser–Micali",
        "BlumGoldwasser": "Blum–Goldwasser", "DodisYampolskiyVRF": "Dodis–Yampolskiy VRF",
        "BonehBoyenSig": "Boneh–Boyen Sig", "BonehBoyenIBE": "Boneh–Boyen IBE",
        "BonehFranklinIBE": "Boneh–Franklin IBE", "CamenischLysyanskayaSig": "CL Signatures",
        "PointchevalSandersSig": "PS Signatures", "BGWBroadcastEnc": "BGW Broadcast Enc",
        "BBGHIBE": "BBG HIBE", "GPVIBE": "GPV IBE", "GPVSignature": "GPV Signature",
        "UCOPRF": "UC OPRF", "UCVOPRF": "UC VOPRF", "UCPOPRF": "UC POPRF",
        "UCPKE": "UC PKE", "UCSignature": "UC Signature", "UCSymmetricAE": "UC Symmetric AE",
        "UCObliviousTransfer": "UC OT", "AnonymousToken": "Anonymous Tokens",
        "AnonymousCreditToken": "UC Anonymous Credit Token", "HDWallet": "HD Wallet",
        "MuSig": "MuSig2", "QROM": "QROM", "BCS": "BCS Transform", "FRI": "FRI",
        "UOV": "UOV", "FAEST": "FAEST", "MAYO": "MAYO", "SNOVA": "SNOVA", "SDitH": "SDitH",
        "BFV": "BFV FHE", "BGV": "BGV FHE", "CKKS": "CKKS FHE", "TFHE": "TFHE",
        "ABY": "ABY 2PC", "ABY3": "ABY3 3PC", "GMW": "GMW MPC", "SPDZ": "SPDZ MPC",
        "Yao": "Yao Garbled Circuits", "Game": "Security Games", "Negligible": "Negligible Functions",
    }
    if name in known:
        return known[name]
    s = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", name)
    s = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1 \2", s)
    return s


def _component_title(comp_key: str, standard_tags: list[str]) -> tuple[str, str]:
    """Return `(full_title, short_title)` for a semantic crypto component."""
    special_titles = {
        "Crypto.Computational.SIS.MLKEM": "ML-KEM Module-SIS Layer (FIPS 203)",
        "Crypto.Protocols.KEM.MLKEM": "ML-KEM KEM Security (FIPS 203)",
        "Crypto.Computational.FROST": "FROST Threshold Scheme (RFC 9591)",
        "Crypto.Protocols.FROST": "FROST Concrete Protocol (RFC 9591)",
        "Crypto.Computational.HQC": "HQC IND-CPA Security (NIST PQC)",
        "Crypto.Primitives.HQC": "HQC Primitives & Sampler (NIST PQC)",
        "Crypto.Computational.DiffieHellman.GapCDH": "DH-KEM / Gap-CDH (RFC 9180)",
        "Crypto.Protocols.UC.Functionality": "UC Ideal Functionalities",
    }
    if comp_key in special_titles:
        full = special_titles[comp_key]
        return full, _truncate(full, 28)
    parts = comp_key.split(".")
    leaf = parts[-1]
    base = _humanize_camel(leaf)
    if len(parts) >= 4 and parts[1] == "Protocols" and parts[2] == "UC" and parts[3] == "Constructions":
        if not base.startswith("UC "):
            base = f"UC {base}"
    elif len(parts) >= 4 and parts[2] in ("LWE", "RLWE", "SIS", "Encryption", "Homomorphic", "Pairing", "MPC", "PIR", "SecretSharing", "Threshold", "Hash", "BlockCipher", "OPRF", "PAKE", "PKE", "KEM", "Cipher", "MAC"):
        parent = _humanize_camel(parts[2])
        if parent.lower() not in base.lower() and leaf not in ("MLKEM", "RFC9497", "FujisakiOkamoto", "Keccak", "HMAC", "SHA2", "MGF1", "AES", "GHASH", "CPace", "PQPAKE", "BLS", "BGLS", "BDN", "BFV", "BGV", "CKKS", "TFHE", "ABY", "ABY3", "GMW", "SPDZ", "Yao", "CBCMode", "CTRMode", "OFBMode", "KEMDEM"):
            base = f"{parent} · {base}"
    if standard_tags:
        tag = standard_tags[0]
        full = f"{base} ({tag})" if tag.lower() not in base.lower() else base
    else:
        full = base
    return full, _truncate(full, 28)


def _component_category(comp_key: str) -> str:
    parts = comp_key.split(".")
    if len(parts) <= 2:
        return parts[-1]
    return f"{parts[1]} / {parts[2]}"


def _detect_standard_tags(comp_key: str, mod_names: list[str], headings: list[str]) -> list[str]:
    """Detect standard/RFC/FIPS/NIST/BIP specs directly implemented by a component."""
    if comp_key == "Crypto.Protocols.UC.Functionality":
        return []
    leaf = comp_key.split(".")[-1]
    if leaf in (
        "ByteString", "Lattice", "PRG", "PRF", "Commitment", "KeySwitch", "KeyGen",
        "Module", "VOLE", "PolyEvalConcrete", "SDitH", "SPDZCircuit", "DiffieHellman",
        "PseudorandomFunction", "FujisakiOkamoto", "HMAC", "MGF1",
    ):
        target = comp_key + " " + " ".join(mod_names)
    else:
        target = comp_key + " " + " ".join(mod_names[:12]) + " " + " ".join(headings[:6])
    tags: list[str] = []
    for pat, short_tag, _ in _STANDARD_SPECS:
        if pat.search(target) and short_tag not in tags:
            tags.append(short_tag)
    return tags


def _classify_tier(comp_key: str, standard_tags: list[str]) -> str:
    if standard_tags:
        return "standard"
    parts = comp_key.split(".")
    if len(parts) >= 2 and parts[1] == "Protocols":
        return "protocol"
    if len(parts) >= 3 and parts[1] == "Computational":
        if parts[2] in _COMPUTATIONAL_PROTOCOL_MARKERS or parts[-1] in _COMPUTATIONAL_PROTOCOL_MARKERS:
            return "protocol"
    return "primitive"


def _pick_primary_module(comp_key: str, mods: list[str], mod_info: dict[str, dict]) -> str:
    """Choose the best headline Lean module inside a component for API/source links."""
    if comp_key in mods:
        return comp_key

    def rank(m: str) -> tuple[int, int, int, str]:
        leaf = m.rsplit(".", 1)[-1]
        preferred = 0 if leaf in ("Security", "Spec", "FIPS204", "Scheme", "Basic", "Core") else 1
        has_doc = 0 if mod_info[m]["doc"] else 1
        return (m.count("."), preferred, has_doc, m)

    return min(mods, key=rank)


def _scan_crypto_tests(
    repo_root: Path, crypto_mods: set[str], extra_files: set[str]
) -> tuple[dict[str, list[dict]], dict[str, int]]:
    """Scan `CslibFrontierTests/Crypto/**/*.lean` and map test coverage back to Crypto modules."""
    test_files: list[Path] = []
    tdir = repo_root / "CslibFrontierTests" / "Crypto"
    if tdir.is_dir():
        test_files.extend(sorted(tdir.rglob("*.lean")))
    seen_paths = {p.resolve() for p in test_files}
    for rel in sorted(extra_files):
        cand = repo_root / rel
        if cand.is_file() and cand.resolve() not in seen_paths:
            test_files.append(cand)
            seen_paths.add(cand.resolve())

    by_mod: dict[str, list[dict]] = defaultdict(list)
    stats = {
        "totalTestFiles": 0,
        "vectorTestFiles": 0,
        "decideTestFiles": 0,
        "securityTestFiles": 0,
    }
    for tf in test_files:
        rel = tf.relative_to(repo_root).as_posix()
        txt = tf.read_text(encoding="utf-8", errors="replace")
        clean_txt = _strip_lean_comments(txt)
        imps = [
            m.removeprefix("CslibFrontier.")
            for m in _LEAN_IMPORT_RE.findall(clean_txt)
            if m.startswith("CslibFrontier.Crypto")
        ]
        if len(imps) > 40:
            continue
        stats["totalTestFiles"] += 1
        has_decide = bool(_DECIDE_RE.search(txt))
        is_sec = bool(_SECURITY_TEST_RE.search(tf.name) or _SECURITY_TEST_RE.search(txt[:3000]))
        is_vec = bool(
            has_decide and (_VECTOR_NAME_RE.search(tf.name) or _VECTOR_TEXT_RE.search(txt[:4000]))
        )
        if is_vec:
            stats["vectorTestFiles"] += 1
            kind = "vector"
        elif is_sec:
            stats["securityTestFiles"] += 1
            kind = "security"
        elif has_decide:
            stats["decideTestFiles"] += 1
            kind = "decide"
        else:
            kind = "unit"
        if has_decide and kind != "decide":
            stats["decideTestFiles"] += 1

        entry = {"path": rel, "kind": kind}
        matched_mods: set[str] = set()
        if rel.startswith("CslibFrontierTests/") and rel.endswith(".lean"):
            mirror = rel[len("CslibFrontierTests/") : -5].replace("/", ".")
            if mirror in crypto_mods:
                matched_mods.add(mirror)
        for sm in imps:
            if sm in crypto_mods:
                matched_mods.add(sm)
        for sm in sorted(matched_mods):
            by_mod[sm].append(entry)
    return by_mod, stats


def _match_assumptions_in_blob(
    blob: str,
    var_type: dict[str, str],
    file_words: set[str],
    exact_to_assump: dict[str, list[str]],
    leaf_to_assumps: dict[str, list[tuple[str, str]]],
) -> set[str]:
    """Match named assumptions in a Lean type/hypothesis fragment using binder receiver types."""
    hits: set[str] = set()
    sig_words = set(_WORD_RE.findall(blob))
    for tok in _IDENT_RE.findall(blob):
        if tok in exact_to_assump:
            hits.update(exact_to_assump[tok])
            continue
        if "." in tok:
            parts = tok.split(".")
            two = f"{parts[-2]}.{parts[-1]}"
            if two in exact_to_assump:
                hits.update(exact_to_assump[two])
                continue
            recv, leaf = parts[-2], parts[-1]
            cands = leaf_to_assumps.get(leaf)
            if not cands:
                continue
            rt = var_type.get(recv, "")
            if rt:
                for owner, aname in cands:
                    if owner and (owner == rt or rt.endswith(owner)):
                        hits.add(aname)
            else:
                for owner, aname in cands:
                    if owner and owner not in _NAMESPACE_OWNERS and owner in sig_words:
                        hits.add(aname)
        else:
            cands = leaf_to_assumps.get(tok)
            if cands and len(cands) == 1 and tok not in _GENERIC_ASSUMPTION_LEAVES and len(tok) >= 4:
                owner, aname = cands[0]
                if not owner or owner in file_words:
                    hits.add(aname)
    return hits


def build_crypto_graph_data(repo_root: Path) -> dict:
    """Build the complete deterministic crypto assumption -> standard reduction graph payload."""
    repo_root = Path(repo_root).resolve()

    # 1. Parse assumptions inventory, reduction witness baseline, and registered crypto results.
    assumptions_raw = parse_assumptions_inventory(repo_root)
    witnesses = parse_reduction_witnesses(repo_root)
    crypto_results = parse_crypto_results(repo_root)

    # 2. Build O(1) lookup tables for explicit assumption matching in Lean theorem hypotheses.
    exact_to_assump: dict[str, list[str]] = defaultdict(list)
    leaf_to_assumps: dict[str, list[tuple[str, str]]] = defaultdict(list)
    for a in assumptions_raw:
        exact_to_assump[a["full"]].append(a["name"])
        exact_to_assump[a["name"]].append(a["name"])
        leaf = a["name"].rsplit(".", 1)[-1]
        owner = a["name"].rsplit(".", 1)[0].rsplit(".", 1)[-1] if "." in a["name"] else ""
        leaf_to_assumps[leaf].append((owner, a["name"]))

    # 3. Scan every Lean file under `CslibFrontier/Crypto/`.
    crypto_dir = repo_root / "CslibFrontier" / "Crypto"
    crypto_files = sorted(crypto_dir.rglob("*.lean")) if crypto_dir.is_dir() else []

    mod_info: dict[str, dict] = {}
    decl_to_mod: dict[str, str] = {}
    tail_to_mods: dict[str, list[str]] = defaultdict(list)
    raw_import_edges = 0

    for fpath in crypto_files:
        rel = fpath.relative_to(repo_root).as_posix()
        short_mod = rel[len("CslibFrontier/") : -5].replace("/", ".")
        text = fpath.read_text(encoding="utf-8", errors="replace")
        clean_text = _strip_lean_comments(text)
        doc, decls, _ = repo_meta._scan_lean_file(text)
        heading = _extract_module_heading(text)
        for full, _, _, is_priv in decls:
            if not is_priv:
                decl_to_mod.setdefault(full, short_mod)
                tail = full.rsplit(".", 1)[-1]
                if short_mod not in tail_to_mods[tail]:
                    tail_to_mods[tail].append(short_mod)

        imps = [
            m.removeprefix("CslibFrontier.")
            for m in _LEAN_IMPORT_RE.findall(clean_text)
            if m.startswith("CslibFrontier.Crypto")
        ]
        raw_import_edges += len(imps)

        # Parse comment-stripped theorem signatures into `(name, hypotheses, conclusion)`.
        thm_sigs = _extract_theorem_signatures(clean_text)
        direct_ppt_certs: list[str] = []
        det_poly_certs: list[str] = []
        assump_hyp_refs: set[str] = set()
        # Track proved reduction steps `concl_assumption <- {hyp_assumptions}` inside this module.
        proved_implications: dict[str, set[str]] = defaultdict(set)

        # Section-level `variable` declarations supply receiver types for dot-notation hypotheses.
        file_var_type: dict[str, str] = {}
        for vm in _VARIABLE_LINE_RE.finditer(clean_text):
            for bm in _BINDER_RE.finditer(vm.group(0)):
                tname = bm.group(2).rsplit(".", 1)[-1]
                for v in bm.group(1).split():
                    file_var_type[v] = tname

        file_words: set[str] | None = None
        for nm, hyps, concl in thm_sigs:
            if concl and _is_atomic_conclusion(concl):
                if _PPT_CERT_HEAD_RE.match(concl):
                    if nm and nm not in direct_ppt_certs:
                        direct_ppt_certs.append(nm)
                elif _DET_POLYTIME_HEAD_RE.match(concl):
                    if nm and nm not in det_poly_certs:
                        det_poly_certs.append(nm)

            if not assumptions_raw:
                continue
            if file_words is None:
                file_words = set(_WORD_RE.findall(clean_text))

            var_type = dict(file_var_type)
            for bm in _BINDER_RE.finditer(hyps):
                tname = bm.group(2).rsplit(".", 1)[-1]
                for v in bm.group(1).split():
                    var_type[v] = tname

            thm_hyps = _match_assumptions_in_blob(
                hyps, var_type, file_words, exact_to_assump, leaf_to_assumps
            )
            # Also recognize Lean dot-prefix theorem names (e.g. `CoCDH.eufCma`, `BlockCipher.PRP.indcpa`).
            if "." in nm:
                pfx = nm.rsplit(".", 1)[0]
                if pfx in exact_to_assump:
                    thm_hyps.update(exact_to_assump[pfx])
                else:
                    pleaf = pfx.rsplit(".", 1)[-1]
                    pcands = leaf_to_assumps.get(pleaf, [])
                    if len(pcands) == 1:
                        thm_hyps.add(pcands[0][1])
                    else:
                        for owner, aname in pcands:
                            if owner and owner in file_words:
                                thm_hyps.add(aname)
            assump_hyp_refs.update(thm_hyps)

            if thm_hyps and concl:
                concl_assumps = _match_assumptions_in_blob(
                    concl, var_type, file_words, exact_to_assump, leaf_to_assumps
                )
                for ca in concl_assumps:
                    for ha in thm_hyps:
                        if ha != ca:
                            proved_implications[ca].add(ha)

        mod_info[short_mod] = {
            "path": rel,
            "heading": heading,
            "doc": doc,
            "imports": imps,
            "directPPTCerts": direct_ppt_certs[:8],
            "detPolyCerts": det_poly_certs[:8],
            "assumpRefs": sorted(assump_hyp_refs),
            "provedImplications": {k: sorted(v) for k, v in proved_implications.items()},
        }

    crypto_mod_set = set(mod_info.keys())

    # 4. Resolve each assumption's defining module in `CslibFrontier/Crypto/`.
    assump_def_mod: dict[str, str] = {}
    for a in assumptions_raw:
        found = decl_to_mod.get(a["full"], "")
        if not found:
            for d, dm in decl_to_mod.items():
                if d.endswith("." + a["name"]) or d == a["name"]:
                    found = dm
                    break
        if not found and "." in a["name"]:
            # Qualified declaration recorded under a partially-popped namespace
            # (e.g., `WordSchemeFamily.Consistent` for
            # `Protocols.ThresholdDecryption.WordSchemeFamily.Consistent`).
            ancestors = [p.lower() for p in a["name"].split(".")[:-1] if len(p) > 2]
            cands = [
                dm for d, dm in decl_to_mod.items()
                if "." in d and a["name"].endswith("." + d)
            ]
            if cands:
                matched = [dm for dm in cands if any(anc in dm.lower() for anc in ancestors)]
                found = matched[0] if matched else cands[0]
        if not found:
            leaf = a["name"].rsplit(".", 1)[-1]
            mods_for_leaf = tail_to_mods.get(leaf, [])
            if "." not in a["name"] and len(mods_for_leaf) == 1:
                found = mods_for_leaf[0]
            elif mods_for_leaf:
                ancestors = [p.lower() for p in a["name"].split(".")[:-1] if len(p) > 2]
                for cand in mods_for_leaf:
                    if ancestors and any(anc in cand.lower() for anc in ancestors):
                        found = cand
                        break
                if not found and "." not in a["name"]:
                    found = mods_for_leaf[0]
        if not found and a["referencedModules"]:
            for rm in a["referencedModules"]:
                if rm in crypto_mod_set:
                    found = rm
                    break
        assump_def_mod[a["name"]] = found

    # 5. Group Crypto modules into deterministic semantic components.
    comp_mods: dict[str, list[str]] = defaultdict(list)
    mod_to_comp: dict[str, str] = {}
    for sm in sorted(mod_info):
        ck = component_key(sm)
        comp_mods[ck].append(sm)
        mod_to_comp[sm] = ck

    # 6. Map tests & test vectors to Crypto modules and components.
    nonvac_extra = {f for a in assumptions_raw for f in a["nonvacuityFiles"]}
    tests_by_mod, test_file_stats = _scan_crypto_tests(repo_root, crypto_mod_set, nonvac_extra)

    # 7. Map reduction witnesses to components and track per-kind modules.
    witness_by_comp: dict[str, list[str]] = defaultdict(list)
    comp_via_mods: dict[str, set[str]] = defaultdict(set)
    comp_gap_mods: dict[str, set[str]] = defaultdict(set)
    for wdecl, winfo in witnesses.items():
        sm = winfo["shortModule"]
        eq_sm = winfo["equalityShortModule"]
        ck = mod_to_comp.get(sm) or mod_to_comp.get(eq_sm) or ""
        winfo["componentId"] = f"component:{ck}" if ck else ""
        target_cks: list[tuple[str, str]] = []
        if ck:
            witness_by_comp[ck].append(wdecl)
            target_cks.append((ck, sm))
        if eq_sm and mod_to_comp.get(eq_sm):
            eq_ck = mod_to_comp[eq_sm]
            if eq_ck != ck:
                witness_by_comp[eq_ck].append(wdecl)
            target_cks.append((eq_ck, eq_sm))
        for tck, tsm in target_cks:
            if not tsm:
                continue
            if winfo["kind"] == "via_certified_program":
                comp_via_mods[tck].add(tsm)
            elif winfo["kind"] == "gap":
                comp_gap_mods[tck].add(tsm)

    # 8. Map registered crypto results to components using FULL theorem/corollary lists.
    results_by_comp: dict[str, list[dict]] = defaultdict(list)
    for res in crypto_results:
        target_comps: set[str] = set()
        for thm in res["theorems"] + res["corollaries"]:
            m = decl_to_mod.get(thm)
            if not m and not thm.startswith("Cslib."):
                m = decl_to_mod.get("Cslib." + thm) or decl_to_mod.get("Cslib.Crypto." + thm)
            if not m:
                tail = thm.rsplit(".", 1)[-1]
                cands = tail_to_mods.get(tail, [])
                if len(cands) == 1:
                    m = cands[0]
            if m and m in mod_to_comp:
                target_comps.add(mod_to_comp[m])
        if not target_comps:
            for imp in res["fileImports"]:
                if imp in mod_to_comp:
                    target_comps.add(mod_to_comp[imp])
        res_summary = {
            "id": res["id"],
            "title": res["title"],
            "citations": res["citations"],
            "theorems": res["theorems"][:4],
            "registryFile": res["registryFile"],
            "registryLine": res["registryLine"],
        }
        for ck in sorted(target_comps):
            results_by_comp[ck].append(res_summary)

    # 9. Build component nodes and assumption nodes.
    nodes_by_id: dict[str, dict] = {}
    comp_direct_assumps: dict[str, dict[str, list[str]]] = defaultdict(lambda: defaultdict(list))
    comp_witness_assumps: dict[str, set[str]] = defaultdict(set)
    comp_witness_via_assumps: dict[str, set[str]] = defaultdict(set)
    comp_witness_gap_assumps: dict[str, set[str]] = defaultdict(set)

    # Connect witness headlines/reasons to named assumptions, preserving witness kind.
    for wdecl, winfo in witnesses.items():
        ck = winfo["componentId"].removeprefix("component:") if winfo["componentId"] else ""
        if not ck:
            continue
        wkind = winfo["kind"]
        hay = f"{winfo['headline']} {winfo['why']}"
        matched_a: set[str] = set()
        for tok in _IDENT_RE.findall(hay):
            if tok in exact_to_assump:
                matched_a.update(exact_to_assump[tok])
            elif "." in tok:
                parts = tok.split(".")
                cands = [
                    ".".join(parts[-2:]),
                    tok.rsplit(".", 1)[0],
                    parts[-2],
                ]
                if len(parts) >= 3:
                    cands.append(".".join(parts[-3:-1]))
                for cand in cands:
                    if cand in exact_to_assump:
                        matched_a.update(exact_to_assump[cand])
                        break
        for aname in matched_a:
            comp_witness_assumps[ck].add(aname)
            if wkind == "via_certified_program":
                comp_witness_via_assumps[ck].add(aname)
            elif wkind == "gap":
                comp_witness_gap_assumps[ck].add(aname)

    direct_ppt_module_total = 0
    for ck in sorted(comp_mods):
        mods = sorted(comp_mods[ck])
        headings = [mod_info[m]["heading"] for m in mods if mod_info[m]["heading"]]
        std_tags = _detect_standard_tags(ck, mods, headings)
        tier = _classify_tier(ck, std_tags)
        title, short_title = _component_title(ck, std_tags)
        primary_mod = _pick_primary_module(ck, mods, mod_info)
        primary_doc = mod_info[primary_mod]["doc"] or next(
            (mod_info[m]["doc"] for m in mods if mod_info[m]["doc"]), ""
        )

        # Probabilistic PPT certification status (strictly distinct from deterministic polytime).
        w_ids = sorted(set(witness_by_comp.get(ck, [])))
        w_via = sum(1 for wid in w_ids if witnesses[wid]["kind"] == "via_certified_program")
        w_gap = sum(1 for wid in w_ids if witnesses[wid]["kind"] == "gap")
        w_exempt = sum(1 for wid in w_ids if witnesses[wid]["kind"] == "exempt")
        direct_ppt_mods = sum(1 for m in mods if mod_info[m]["directPPTCerts"])
        det_poly_mods = sum(1 for m in mods if mod_info[m]["detPolyCerts"])
        direct_ppt_module_total += direct_ppt_mods
        if w_gap > 0:
            ppt_status = "gap"
        elif w_via > 0 or direct_ppt_mods > 0:
            ppt_status = "certified"
        elif w_exempt > 0:
            ppt_status = "exempt"
        else:
            ppt_status = "unmapped"

        # Test coverage aggregation.
        seen_test: dict[str, str] = {}
        kind_prio = {"vector": 0, "security": 1, "decide": 2, "unit": 3}
        for m in mods:
            for t in tests_by_mod.get(m, ()):
                prev = seen_test.get(t["path"])
                if prev is None or kind_prio[t["kind"]] < kind_prio[prev]:
                    seen_test[t["path"]] = t["kind"]
        tests_list = [
            {"path": p, "kind": k}
            for p, k in sorted(seen_test.items(), key=lambda kv: (kind_prio[kv[1]], kv[0]))
        ]
        if any(t["kind"] == "vector" for t in tests_list):
            test_cov = "vectors"
        elif tests_list:
            test_cov = "tested"
        else:
            test_cov = "untested"

        # Collect direct theorem-hypothesis assumption references across constituent modules.
        for m in mods:
            for aname in mod_info[m]["assumpRefs"]:
                if m not in comp_direct_assumps[ck][aname]:
                    comp_direct_assumps[ck][aname].append(m)
        for aname in sorted(comp_witness_assumps.get(ck, ())):
            if not comp_direct_assumps[ck][aname]:
                comp_direct_assumps[ck][aname].append(primary_mod)

        nid = f"component:{ck}"
        ppt_stats: dict[str, int] = {
            "directModules": direct_ppt_mods,
            "viaCertified": w_via,
            "gap": w_gap,
            "exempt": w_exempt,
        }
        if det_poly_mods:
            ppt_stats["polyTimeModules"] = det_poly_mods
        node_obj: dict = {
            "id": nid,
            "title": title,
            "shortTitle": short_title,
            "tier": tier,
            "category": _component_category(ck),
            "primaryModule": primary_mod,
            "primaryPath": mod_info[primary_mod]["path"],
            "modules": mods,
            "moduleCount": len(mods),
            "pptStatus": ppt_status,
            "pptStats": ppt_stats,
            "testCoverage": test_cov,
            "testCount": len(tests_list),
            "inDegree": 0,
            "outDegree": 0,
        }
        if primary_doc:
            node_obj["docstring"] = primary_doc
        if std_tags:
            node_obj["standardTags"] = std_tags
        if w_ids:
            node_obj["witnessIds"] = w_ids
        if tests_list:
            node_obj["tests"] = tests_list[:15]
        if results_by_comp.get(ck):
            node_obj["results"] = results_by_comp[ck]
        dir_assumps = sorted(f"assumption:{a}" for a in comp_direct_assumps[ck])
        if dir_assumps:
            node_obj["directAssumptions"] = dir_assumps
        nodes_by_id[nid] = node_obj

    # Build assumption nodes (Tier 0).
    for a in assumptions_raw:
        aname = a["name"]
        nid = f"assumption:{aname}"
        def_mod = assump_def_mod.get(aname, "")
        def_comp = mod_to_comp.get(def_mod, "")
        leaf = aname.rsplit(".", 1)[-1]
        short_title = _truncate(aname if len(aname) <= 28 else leaf, 28)
        a_tests: list[dict] = []
        for nf in a["nonvacuityFiles"]:
            a_tests.append({"path": nf, "kind": "security"})
        if def_mod:
            seen_p = {t["path"] for t in a_tests}
            for t in tests_by_mod.get(def_mod, ()):
                if t["path"] not in seen_p:
                    a_tests.append(t)
                    seen_p.add(t["path"])
        a_test_cov = (
            "vectors" if any(t["kind"] == "vector" for t in a_tests)
            else "tested" if a_tests
            else "untested"
        )
        def_node = nodes_by_id.get(f"component:{def_comp}") if def_comp else None
        a_ppt = def_node["pptStatus"] if def_node else "unmapped"
        anode: dict = {
            "id": nid,
            "title": aname,
            "shortTitle": short_title,
            "tier": "assumption",
            "category": a["section"] or "Assumptions",
            "primaryModule": def_mod,
            "primaryPath": mod_info[def_mod]["path"] if def_mod in mod_info else a["file"],
            "moduleCount": 1 if def_mod else 0,
            "assumptionStatus": a["status"],
            "locatorVerified": a["locatorVerified"],
            "assumptionName": aname,
            "assumptionFull": a["full"],
            "assumptionLine": a["line"],
            "pptStatus": a_ppt,
            "pptStats": def_node["pptStats"] if def_node else {
                "directModules": 0, "viaCertified": 0, "gap": 0, "exempt": 0
            },
            "testCoverage": a_test_cov,
            "testCount": len(a_tests),
            "inDegree": 0,
            "outDegree": 0,
        }
        if def_mod:
            anode["modules"] = [def_mod]
        if a["source"] or a["deviations"]:
            anode["docstring"] = a["source"] or a["deviations"]
        if a["source"]:
            anode["assumptionSource"] = a["source"]
        if a["deviations"]:
            anode["assumptionDeviations"] = a["deviations"]
        if a["nonvacuityFile"]:
            anode["nonvacuityFile"] = a["nonvacuityFile"]
        if a["nonvacuityDecl"]:
            anode["nonvacuityDecl"] = a["nonvacuityDecl"]
        if def_node and def_node.get("witnessIds"):
            anode["witnessIds"] = def_node["witnessIds"]
        if a_tests:
            anode["tests"] = a_tests[:10]
        nodes_by_id[nid] = anode

    # 10. Build directed edges:
    #   (a) assumption -> component (`reduction`, `reduction-gap`, or `assumes`)
    #   (b) component -> component (`import`, derived from Lean module imports)
    edges_list: list[dict] = []
    valid_ids = set(nodes_by_id.keys())

    for ck in sorted(comp_direct_assumps):
        dst_id = f"component:{ck}"
        if dst_id not in valid_ids:
            continue
        w_via_assumps = comp_witness_via_assumps.get(ck, set())
        w_gap_assumps = comp_witness_gap_assumps.get(ck, set())
        via_mods = comp_via_mods.get(ck, set())
        gap_mods = comp_gap_mods.get(ck, set())
        # If a gap witness lives in `ck` with no specific assumption matched in `why`/`headline`
        # AND `ck` has no `via_certified_program` entries (e.g. ML-DSA QROM signing gap), flag
        # concrete assumptions in the gap component only when they lack a separate `via` witness.
        unscoped_gap_comp = bool(gap_mods) and not w_gap_assumps and not via_mods
        for aname in sorted(comp_direct_assumps[ck]):
            src_id = f"assumption:{aname}"
            if src_id not in valid_ids:
                continue
            src_node = nodes_by_id[src_id]
            ev_mods = sorted(comp_direct_assumps[ck][aname])
            is_vocab = src_node.get("assumptionStatus") == "vocabulary"
            in_gap_mod = any(m in gap_mods for m in ev_mods)
            in_via_mod = any(m in via_mods for m in ev_mods)
            has_colocated_ppt = any(
                bool(mod_info[m]["directPPTCerts"])
                or any(
                    imp in mod_info
                    and mod_to_comp.get(imp) == ck
                    and imp not in gap_mods
                    and bool(mod_info[imp]["directPPTCerts"])
                    for imp in mod_info[m]["imports"]
                )
                for m in ev_mods
                if m in mod_info
            )
            if is_vocab:
                ekind = "assumes"
            elif aname in w_gap_assumps or in_gap_mod or (unscoped_gap_comp and aname not in w_via_assumps):
                ekind = "reduction-gap"
            elif aname in w_via_assumps or in_via_mod or has_colocated_ppt:
                ekind = "reduction"
            else:
                ekind = "assumes"
            edges_list.append({
                "source": src_id,
                "target": dst_id,
                "kind": ekind,
                "weight": len(ev_mods),
                "evidence": ev_mods[:2],
            })

    # Component-to-component import edges (aggregated from raw module imports).
    comp_edge_mods: dict[tuple[str, str], list[str]] = defaultdict(list)
    for sm, info in mod_info.items():
        c_dst = mod_to_comp[sm]
        for imp in info["imports"]:
            c_src = mod_to_comp.get(imp)
            if c_src and c_src != c_dst:
                pair = (c_src, c_dst)
                if sm not in comp_edge_mods[pair]:
                    comp_edge_mods[pair].append(sm)

    comp_edges_raw: list[tuple[str, str, list[str]]] = []
    seen_pairs: set[tuple[str, str]] = set()
    for (u, v), ev in sorted(comp_edge_mods.items()):
        if (u, v) in seen_pairs:
            continue
        if (v, u) in comp_edge_mods:
            rev_ev = comp_edge_mods[(v, u)]
            seen_pairs.add((u, v))
            seen_pairs.add((v, u))
            tu = TIER_ORDER[nodes_by_id[f"component:{u}"]["tier"]]
            tv = TIER_ORDER[nodes_by_id[f"component:{v}"]["tier"]]
            if (tu, -len(ev), u) <= (tv, -len(rev_ev), v):
                comp_edges_raw.append((u, v, sorted(ev)))
            else:
                comp_edges_raw.append((v, u, sorted(rev_ev)))
        else:
            seen_pairs.add((u, v))
            comp_edges_raw.append((u, v, sorted(ev)))

    # Break any remaining longer cycle deterministically using Kahn ordering on components.
    adj_tmp: dict[str, list[str]] = defaultdict(list)
    indeg_tmp: dict[str, int] = {ck: 0 for ck in comp_mods}
    for u, v, _ in comp_edges_raw:
        adj_tmp[u].append(v)
        indeg_tmp[v] += 1

    topo_rank: dict[str, int] = {}
    remaining = set(comp_mods.keys())
    rank_idx = 0
    while remaining:
        zeros = sorted(
            (ck for ck in remaining if indeg_tmp[ck] == 0),
            key=lambda ck: (TIER_ORDER[nodes_by_id[f"component:{ck}"]["tier"]], ck),
        )
        if zeros:
            q = deque(zeros)
            while q:
                cur = q.popleft()
                if cur not in remaining:
                    continue
                remaining.remove(cur)
                topo_rank[cur] = rank_idx
                rank_idx += 1
                for nxt in sorted(adj_tmp[cur]):
                    if nxt in remaining:
                        indeg_tmp[nxt] -= 1
                        if indeg_tmp[nxt] == 0:
                            q.append(nxt)
        else:
            pick = min(
                remaining,
                key=lambda ck: (
                    TIER_ORDER[nodes_by_id[f"component:{ck}"]["tier"]],
                    indeg_tmp[ck],
                    ck,
                ),
            )
            remaining.remove(pick)
            topo_rank[pick] = rank_idx
            rank_idx += 1
            for nxt in sorted(adj_tmp[pick]):
                if nxt in remaining:
                    indeg_tmp[nxt] = max(0, indeg_tmp[nxt] - 1)

    for u, v, ev in comp_edges_raw:
        src_id = f"component:{u}"
        dst_id = f"component:{v}"
        if src_id not in valid_ids or dst_id not in valid_ids:
            continue
        is_acyclic = topo_rank[u] < topo_rank[v]
        edge_obj: dict = {
            "source": src_id,
            "target": dst_id,
            "kind": "import",
            "weight": len(ev),
        }
        if not is_acyclic:
            edge_obj["acyclic"] = False
        edges_list.append(edge_obj)

    edges_list.sort(key=lambda e: (e["source"], e["target"], e["kind"]))

    # Compute exact assumption cones per component:
    # A component's exact assumptions are its direct theorem-hypothesis assumptions (both concrete
    # and vocabulary, keeping UI cones and `transitiveDependentCount` 100% consistent) — never
    # blindly inheriting unrelated assumptions from utility files imported only for shared types!
    exact_dep_counts: dict[str, int] = defaultdict(int)
    for ck in sorted(comp_mods):
        nid = f"component:{ck}"
        nd = nodes_by_id[nid]
        exact_all = sorted(
            aid for aid in nd.get("directAssumptions", ())
            if aid in valid_ids
        )
        nd["exactAssumptions"] = exact_all
        for aid in exact_all:
            exact_dep_counts[aid] += 1

    # Compute degrees and adjacency on acyclic edges for downstream/upstream counts.
    fwd_acyclic: dict[str, list[str]] = defaultdict(list)
    for e in edges_list:
        nodes_by_id[e["source"]]["outDegree"] += 1
        nodes_by_id[e["target"]]["inDegree"] += 1
        if e.get("acyclic", True):
            fwd_acyclic[e["source"]].append(e["target"])

    # 11. Build assumptions & standards summary arrays.
    assumptions_out: list[dict] = []
    for a in assumptions_raw:
        nid = f"assumption:{a['name']}"
        direct_deps = sorted(set(fwd_acyclic.get(nid, ())))
        def_mod = assump_def_mod.get(a["name"], "")
        def_comp = mod_to_comp.get(def_mod, "")
        assumptions_out.append({
            "nodeId": nid,
            "name": a["name"],
            "full": a["full"],
            "status": a["status"],
            "locatorVerified": a["locatorVerified"],
            "section": a["section"],
            "bibKeys": a["bibKeys"],
            "definingModule": def_mod,
            "definingComponent": f"component:{def_comp}" if def_comp else "",
            "nonvacuityFile": a["nonvacuityFile"],
            "line": a["line"],
            "directDependentCount": len(direct_deps),
            "transitiveDependentCount": exact_dep_counts.get(nid, len(direct_deps)),
        })

    standards_out: list[dict] = []
    for nid, nd in sorted(nodes_by_id.items()):
        if nd["tier"] != "standard":
            continue
        non_vocab_assumps = [
            aid for aid in nd.get("exactAssumptions", [])
            if nodes_by_id[aid].get("assumptionStatus") != "vocabulary"
        ]
        standards_out.append({
            "nodeId": nid,
            "title": nd["title"],
            "standardTags": nd.get("standardTags", []),
            "primaryModule": nd["primaryModule"],
            "moduleCount": nd["moduleCount"],
            "pptStatus": nd["pptStatus"],
            "testCoverage": nd["testCoverage"],
            "directAssumptions": nd.get("directAssumptions", []),
            "transitiveAssumptions": non_vocab_assumps,
            "resultCount": len(nd.get("results", [])),
        })
    standards_out.sort(key=lambda s: (-len(s["transitiveAssumptions"]), -s["moduleCount"], s["title"]))

    # 12. Sort nodes deterministically and compute summary KPIs.
    nodes_list = sorted(nodes_by_id.values(), key=lambda n: (TIER_ORDER[n["tier"]], n["id"]))

    tier_counts = {t: 0 for t in ("assumption", "primitive", "protocol", "standard")}
    ppt_counts = {"certified": 0, "gap": 0, "exempt": 0, "unmapped": 0}
    test_node_counts = {"vectors": 0, "tested": 0, "untested": 0}
    for nd in nodes_list:
        tier_counts[nd["tier"]] += 1
        if nd["tier"] != "assumption":
            ppt_counts[nd["pptStatus"]] += 1
            test_node_counts[nd["testCoverage"]] += 1

    baseline_kinds = {"via_certified_program": 0, "gap": 0, "exempt": 0}
    for w in witnesses.values():
        k = w["kind"]
        if k in baseline_kinds:
            baseline_kinds[k] += 1

    standard_rows = [a for a in assumptions_raw if a["status"] == "standard"]
    summary = {
        "totalNodes": len(nodes_list),
        "totalEdges": len(edges_list),
        "totalAcyclicEdges": sum(1 for e in edges_list if e.get("acyclic", True)),
        "totalCryptoModules": len(mod_info),
        "totalCryptoImportEdges": raw_import_edges,
        "tierCounts": tier_counts,
        "assumptionCounts": {
            "total": len(assumptions_raw),
            "standard": len(standard_rows),
            "novel": sum(1 for a in assumptions_raw if a["status"] == "novel"),
            "vocabulary": sum(1 for a in assumptions_raw if a["status"] == "vocabulary"),
            "locatorVerified": sum(1 for a in standard_rows if a["locatorVerified"] is True),
            "locatorUnverified": sum(1 for a in assumptions_raw if a["locatorVerified"] is False),
            "withNonvacuity": sum(1 for a in assumptions_raw if a["nonvacuityFile"]),
        },
        "pptCounts": {
            **ppt_counts,
            "baselineTotal": len(witnesses),
            "baselineViaCertified": baseline_kinds["via_certified_program"],
            "baselineGap": baseline_kinds["gap"],
            "baselineExempt": baseline_kinds["exempt"],
            "directCertifiedModules": direct_ppt_module_total,
        },
        "testCounts": {
            **test_file_stats,
            "nodesWithVectors": test_node_counts["vectors"],
            "nodesTested": test_node_counts["tested"],
            "nodesUntested": test_node_counts["untested"],
        },
        "registeredResultsCount": len(crypto_results),
        "standardsCount": len(standards_out),
    }

    return {
        "schemaVersion": 1,
        "summary": summary,
        "nodes": nodes_list,
        "edges": edges_list,
        "assumptions": assumptions_out,
        "standards": standards_out,
        "reductionWitnesses": witnesses,
    }


def _git_head_meta(repo_root: Path) -> tuple[str, int]:
    """Return `(head_sha, commit_unix_timestamp)` falling back safely when `.git` is absent."""
    try:
        out = subprocess.check_output(
            ["git", "-C", str(repo_root), "log", "-1", "--format=%H %ct"],
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=5,
        ).strip()
        parts = out.split()
        if len(parts) == 2 and parts[1].isdigit():
            return parts[0], int(parts[1])
    except (OSError, subprocess.SubprocessError):
        pass
    return "000000000000", int(dt.datetime.now(dt.timezone.utc).timestamp())


def _safe_json(obj) -> str:
    # Escape `<` identically to `tools/viz/pages.py` to prevent `</script>` or `<!--` breakouts.
    return json.dumps(obj, separators=(",", ":"), sort_keys=False).replace("<", "\\u003c")


_INLINE_CSS = """<style>
.cg-tiles { margin-bottom: 18px; }
.cg-panel-bar {
  display: flex; flex-wrap: wrap; gap: 8px 10px; align-items: center; margin: 0 0 12px;
}
.cg-panel-bar input[type="search"] { min-width: 240px; flex: 1 1 260px; }
.cg-jump-row {
  display: flex; flex-wrap: wrap; gap: 6px; align-items: center; margin: 0 0 14px;
}
.cg-jump-label { font-size: 12.5px; color: var(--ink2); font-weight: 600; margin-right: 2px; }
.cg-stage {
  display: grid; grid-template-columns: minmax(0, 1.55fr) minmax(300px, 0.95fr);
  gap: 16px; align-items: start;
}
@media (max-width: 980px) { .cg-stage { grid-template-columns: minmax(0, 1fr); } }
.cg-canvas-card { padding: 12px; display: flex; flex-direction: column; gap: 10px; min-width: 0; }
.cg-toolbar {
  display: flex; flex-wrap: wrap; gap: 8px; align-items: center; justify-content: space-between;
}
.cg-toolbar-group { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; }
.cg-svg-viewport {
  position: relative; width: 100%; height: 640px; overflow: hidden;
  border: 1px solid var(--line); border-radius: 8px; background: var(--plane);
  cursor: grab; user-select: none; touch-action: none;
}
.cg-svg-viewport:active { cursor: grabbing; }
.cg-svg-viewport svg { display: block; width: 100%; height: 100%; }
.cg-zoom-box {
  position: absolute; right: 10px; bottom: 10px; display: flex; gap: 4px;
  background: var(--surface); border: 1px solid var(--line); border-radius: 7px; padding: 3px;
  box-shadow: var(--shadow);
}
.cg-zoom-box button {
  border: 0; background: transparent; color: var(--ink); font: 600 13px/1 system-ui, sans-serif;
  min-width: 26px; height: 26px; border-radius: 5px; cursor: pointer; padding: 0 6px;
}
.cg-zoom-box button:hover { background: var(--hover); }
.cg-legend {
  display: flex; flex-wrap: wrap; gap: 8px 16px; align-items: center;
  font-size: 12px; color: var(--ink2); padding-top: 4px; border-top: 1px solid var(--line);
}
.cg-legend-item { display: inline-flex; align-items: center; gap: 5px; }
.cg-swatch { width: 10px; height: 10px; border-radius: 3px; flex: none; display: inline-block; }
.cg-line-swatch { width: 18px; height: 2px; display: inline-block; flex: none; }
.cg-node { cursor: pointer; }
.cg-node rect.cg-box { transition: stroke 0.12s ease, stroke-width 0.12s ease, opacity 0.12s ease; }
.cg-node:hover rect.cg-box { stroke: var(--focus); stroke-width: 1.8; }
.cg-node.cg-selected rect.cg-box { stroke: var(--focus); stroke-width: 2.4; }
.cg-node.cg-dim { opacity: 0.24; }
.cg-edge { fill: none; pointer-events: none; transition: opacity 0.12s ease, stroke-width 0.12s ease; }
.cg-edge.cg-dim { opacity: 0.08; }
.cg-edge.cg-hi { opacity: 0.92; stroke-width: 2; }
.cg-table-wrap { max-height: 680px; overflow: auto; border: 1px solid var(--line); border-radius: 8px; }
.cg-badge {
  display: inline-flex; align-items: center; gap: 4px; font-size: 11.5px; font-weight: 550;
  padding: 1px 7px; border-radius: 999px; border: 1px solid var(--line);
  background: var(--plane); color: var(--ink2); white-space: nowrap;
}
.cg-badge-good { border-color: var(--good); color: var(--good); }
.cg-badge-gap { border-color: var(--critical); color: var(--critical); }
.cg-badge-warn { border-color: var(--warning); color: var(--ink); }
.cg-badge-std { border-color: var(--s4); color: var(--ink); }
.cg-badge-proto { border-color: var(--s3); color: var(--ink); }
.cg-badge-prim { border-color: var(--s1); color: var(--ink); }
.cg-badge-assump { border-color: var(--s7); color: var(--ink); }
.cg-badge-novel { border-color: var(--s2); color: var(--s2); }
.cg-badges { display: flex; flex-wrap: wrap; gap: 5px; margin: 6px 0 10px; }
.cg-witness {
  border: 1px solid var(--line); border-radius: 7px; padding: 8px 10px;
  margin-bottom: 8px; background: var(--plane); font-size: 12.5px;
}
.cg-witness-head {
  display: flex; justify-content: space-between; gap: 8px; align-items: baseline; flex-wrap: wrap;
}
.cg-witness-meta { margin-top: 4px; color: var(--ink2); display: flex; flex-direction: column; gap: 2px; }
.cg-witness details { margin-top: 4px; }
.cg-witness summary { cursor: pointer; color: var(--link); font-size: 12px; }
.cg-chip-list { display: flex; flex-wrap: wrap; gap: 5px; }
.cg-node-chip {
  display: inline-flex; align-items: center; gap: 5px; padding: 3px 8px; font-size: 12px;
  border-radius: 6px; border: 1px solid var(--line); background: var(--plane); color: var(--ink);
  cursor: pointer; text-align: left; font-family: inherit;
}
.cg-node-chip:hover { border-color: var(--focus); background: var(--hover); }
.cg-list-item {
  padding: 6px 0; border-top: 1px solid var(--line); font-size: 13px;
}
.cg-list-item:first-child { border-top: 0; padding-top: 0; }
.cg-banner {
  font-size: 12.5px; color: var(--ink2); padding: 6px 10px; border-radius: 6px;
  background: var(--plane); border: 1px solid var(--line);
  display: flex; flex-wrap: wrap; gap: 8px; justify-content: space-between; align-items: center;
}
</style>"""

_PAGE_BODY = """<div class="eyebrow">Explore · Cryptography</div>
<h1>Crypto reduction graph</h1>
<p class="sub">Trace formalized standards and protocols down through intermediate cryptographic
primitives to named hardness assumptions in <code>manual/programs-crypto-and-probability/assumptions.md</code>,
with PPT reduction certification from <code>scripts/reduction_witnesses_baseline.json</code>,
registered results from <code>CslibFrontierResults</code>, and test-vector coverage from
<code>CslibFrontierTests/Crypto</code>. Click any node to highlight its full upstream assumption cone
and downstream dependents.</p>

<div class="tiles cg-tiles" id="cg-tiles"></div>

<div class="cg-panel-bar">
  <input type="search" id="cg-q" placeholder="Search standards, protocols, primitives, assumptions, RFC/FIPS, modules, or results…" aria-label="Search crypto reduction graph" autofocus>
  <select id="cg-ppt" aria-label="Filter by PPT reduction certification status">
    <option value="all">PPT: All statuses</option>
    <option value="certified">PPT: Certified</option>
    <option value="gap">PPT: Gap</option>
    <option value="exempt">PPT: Exempt</option>
    <option value="unmapped">PPT: Unmapped</option>
  </select>
  <select id="cg-tests" aria-label="Filter by test coverage">
    <option value="all">Tests: All coverage</option>
    <option value="vectors">Tests: Test vectors</option>
    <option value="tested">Tests: Tested</option>
    <option value="untested">Tests: Untested</option>
  </select>
</div>

<div class="cg-panel-bar">
  <div class="seg" id="cg-tier" role="group" aria-label="Filter by cryptographic tier">
    <button type="button" data-tier="all" aria-pressed="true">All tiers</button>
    <button type="button" data-tier="standards_protocols" aria-pressed="false">Standards &amp; Protocols</button>
    <button type="button" data-tier="standard" aria-pressed="false">Standards</button>
    <button type="button" data-tier="protocol" aria-pressed="false">Protocols</button>
    <button type="button" data-tier="primitive" aria-pressed="false">Primitives</button>
    <button type="button" data-tier="assumption" aria-pressed="false">Hardness Assumptions</button>
  </div>
  <div class="chips" id="cg-astatus" role="group" aria-label="Filter assumption status">
    <button type="button" class="chip" data-astatus="standard" aria-pressed="true">Standard assumptions</button>
    <button type="button" class="chip" data-astatus="novel" aria-pressed="true">Novel assumptions</button>
    <button type="button" class="chip" data-astatus="vocabulary" aria-pressed="false">Vocabulary</button>
  </div>
</div>

<div class="cg-jump-row" id="cg-standards-jump"></div>

<div class="cg-stage">
  <section class="card cg-canvas-card" aria-label="Interactive reduction graph">
    <div class="cg-toolbar">
      <div class="cg-toolbar-group">
        <button type="button" class="chip" id="cg-view-toggle" aria-pressed="false">Show as table</button>
        <button type="button" class="chip" id="cg-focus-toggle" aria-pressed="true">Focus selected cone</button>
        <button type="button" class="chip" id="cg-dir-toggle" aria-pressed="false">Top → Bottom</button>
        <button type="button" class="chip" id="cg-clear-btn">Clear selection</button>
      </div>
      <span class="small num" id="cg-count"></span>
    </div>
    <div id="cg-banner" class="cg-banner" hidden></div>
    <div id="cg-dag-wrap" class="cg-svg-viewport">
      <svg id="cg-svg" data-dag="1" role="img" aria-label="Layered cryptographic reduction DAG"></svg>
      <div class="cg-zoom-box" role="group" aria-label="Graph zoom controls">
        <button type="button" id="cg-zoom-in" aria-label="Zoom in" title="Zoom in (+)">+</button>
        <button type="button" id="cg-zoom-out" aria-label="Zoom out" title="Zoom out (−)">−</button>
        <button type="button" id="cg-zoom-fit" aria-label="Fit graph" title="Reset zoom and pan">Fit</button>
      </div>
    </div>
    <div id="cg-table-wrap" class="cg-table-wrap" hidden></div>
    <div class="cg-legend" aria-label="Graph legend">
      <span class="cg-legend-item"><span class="cg-swatch" style="background:var(--s7)"></span>Standard assumption</span>
      <span class="cg-legend-item"><span class="cg-swatch" style="background:var(--s2)"></span>Novel assumption</span>
      <span class="cg-legend-item"><span class="cg-swatch" style="background:var(--s1)"></span>Primitive</span>
      <span class="cg-legend-item"><span class="cg-swatch" style="background:var(--s3)"></span>Protocol</span>
      <span class="cg-legend-item"><span class="cg-swatch" style="background:var(--s4)"></span>Standard / Spec</span>
      <span class="cg-legend-item"><span class="cg-line-swatch" style="border-top:2px dashed var(--s7);background:transparent;height:0"></span>Assumes</span>
      <span class="cg-legend-item"><span class="cg-line-swatch" style="background:var(--good)"></span>Certified PPT reduction</span>
      <span class="cg-legend-item"><span class="cg-line-swatch" style="background:var(--critical)"></span>PPT gap reduction</span>
      <span class="cg-legend-item"><span class="cg-line-swatch" style="border-top:2px dotted var(--s7);background:transparent;height:0"></span>Transitive (focus)</span>
      <span class="cg-legend-item"><span class="cg-line-swatch" style="background:var(--axis)"></span>Module import</span>
    </div>
  </section>

  <aside class="card detail" id="cg-detail" aria-live="polite"></aside>
</div>"""

_SHELL = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<meta name="description" content="{description}">
<link rel="stylesheet" href="viz.css">
{inline_css}
</head><body>
<main>
{body}
</main>
<script id="data" type="application/json">{data}</script>
<script src="viz.js"></script>
<script src="crypto-graph.js"></script>
</body></html>
"""


def write_crypto_graph_page(
    out_dir: Path,
    repo_root: Path,
    *,
    sha: str | None = None,
    timestamp: int | None = None,
    repo_url: str = DEFAULT_REPO_URL,
    lean: bool = False,
    prs: bool = False,
    agents: bool = False,
    stats: bool = False,
) -> Path:
    """Generate `crypto-graph.html` in `out_dir` and refresh required static assets."""
    out_dir = Path(out_dir)
    repo_root = Path(repo_root).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    for asset in ("crypto-graph.js", "viz.css", "viz.js"):
        src = ASSETS / asset
        if src.is_file():
            shutil.copyfile(src, out_dir / asset)

    head_sha, head_ts = _git_head_meta(repo_root)
    meta = {
        "sha": sha or head_sha,
        "time": timestamp if timestamp is not None else head_ts,
        "repoUrl": repo_url,
        "apiRoot": "../",
        "libRoot": "CslibFrontier",
        "areas": SITE_AREAS,
        "lean": lean,
        "prs": prs,
        "agents": agents,
        "stats": stats,
    }
    graph_data = build_crypto_graph_data(repo_root)
    payload = {"meta": meta, "graph": graph_data}

    out_html = out_dir / "crypto-graph.html"
    out_html.write_text(
        _SHELL.format(
            title=html.escape("Crypto reduction graph · cslib-frontier views"),
            description=html.escape(
                "Interactive cryptographic reduction graph tracing standards and protocols "
                "through primitives to named hardness assumptions, PPT reduction witnesses, "
                "registered results, and test-vector coverage."
            ),
            inline_css=_INLINE_CSS,
            body=_PAGE_BODY.strip(),
            data=_safe_json(payload),
        ),
        encoding="utf-8",
    )
    return out_html


def resolve_repo_root(hint: Path) -> Path:
    """Resolve the git repository root from a hint path (or fall back to `hint`)."""
    hint = hint.resolve()
    try:
        out = subprocess.check_output(
            ["git", "-C", str(hint), "rev-parse", "--show-toplevel"],
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=5,
        ).strip()
        if out:
            return Path(out)
    except (OSError, subprocess.SubprocessError):
        pass
    return hint


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Generate the interactive crypto assumption-to-standard reduction graph page."
    )
    ap.add_argument("--out", type=Path, required=True, help="output directory for crypto-graph.html")
    ap.add_argument(
        "--repo",
        type=Path,
        default=HERE.parent.parent,
        help="repository root (defaults to parent of tools/viz)",
    )
    ap.add_argument("--repo-url", default=DEFAULT_REPO_URL, help="repository URL for source links")
    args = ap.parse_args(argv)

    repo_root = resolve_repo_root(args.repo)
    out_path = write_crypto_graph_page(args.out, repo_root, repo_url=args.repo_url)
    raw = out_path.read_text(encoding="utf-8")
    m = re.search(r'<script id="data" type="application/json">(.*?)</script>', raw, re.S)
    summary = json.loads(m.group(1))["graph"]["summary"] if m else {}
    size_kb = out_path.stat().st_size / 1024
    print(
        f"wrote {out_path} ({size_kb:.1f} KB): "
        f"{summary.get('totalNodes', 0)} nodes, "
        f"{summary.get('totalEdges', 0)} edges, "
        f"{summary.get('assumptionCounts', {}).get('total', 0)} assumptions, "
        f"{summary.get('standardsCount', 0)} standards, "
        f"{summary.get('registeredResultsCount', 0)} results"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
