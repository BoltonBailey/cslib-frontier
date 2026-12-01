# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Parse the cryptographic assumptions inventory, advisory baselines, and security theorems."""

from __future__ import annotations

import json
import re
from pathlib import Path

import common

ASSUMPTIONS_REL = "manual/programs-crypto-and-probability/assumptions.md"
PREMISES_BASELINE_REL = "scripts/security_premises_baseline.json"
REDUCTIONS_BASELINE_REL = "scripts/reduction_witnesses_baseline.json"

# Generic bare identifiers that must only match in qualified form (never e.g. `(Witness : Type)`).
_QUALIFIED_ONLY_SHORTS = frozenset({
    "Witness", "Secure", "Valid", "Sound", "Private", "Correct", "Complete", "Uniform",
    "Scheme", "Instance", "Oracle", "Program", "State",
})

_MD_LINK_RE = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")
_CODE_SPAN_RE = re.compile(r"`([^`]+)`")

# Flagship cryptographic constructions and the path substrings + keywords identifying their modules.
FLAGSHIPS: list[tuple[str, str, str, tuple[str, ...]]] = [
    ("ml-kem", "ML-KEM / Kyber", "Module-LWE KEM (FIPS 203 / Kyber)",
     ("Crypto/Computational/SIS/MLKEM", "Crypto/Protocols/KEM/MLKEM")),
    ("ml-dsa", "ML-DSA & Module-SIS", "Lattice signatures & Module-SIS/LWE (FIPS 204 / Dilithium)",
     ("Crypto/Computational/MLDSA", "Crypto/Computational/SIS/Basic", "Crypto/Computational/SIS/Module",
      "Crypto/Computational/Falcon")),
    ("slh-dsa", "SLH-DSA & Hash Signatures", "Stateless hash-based & Merkle tree signatures (FIPS 205)",
     ("Crypto/Primitives/SLHDSA", "Crypto/Computational/MerkleSignature",
      "Crypto/Computational/TreeSignature", "Crypto/Computational/TCRSignature")),
    ("hqc", "HQC", "Quasi-cyclic code-based KEM (NIST PQC)",
     ("Crypto/Computational/HQC", "Crypto/Primitives/HQC")),
    ("fhe", "FHE & LWE Encryption", "Regev, GSW & bootstrapped homomorphic encryption",
     ("Crypto/Computational/Homomorphic", "Crypto/Computational/LWE")),
    ("garbling", "Yao & Half-Gates Garbling", "Bellare–Hoang–Rogaway schemes, CCR half-gates & Yao 2PC",
     ("Crypto/Primitives/Garbling", "Crypto/Computational/CircularCorrelationRobust",
      "Crypto/Protocols/MPC/Yao")),
    ("mpc", "MPC, GMW & Oblivious Transfer", "OT, IKNP correlation-robust extension, GMW & secret sharing",
     ("Crypto/Protocols/MPC", "Crypto/Protocols/OT", "Crypto/Computational/GMW",
      "Crypto/Computational/CorrelationRobust", "Crypto/Protocols/SecretSharing")),
    ("uc", "Universal Composability", "Canetti call-bounded & adaptive UC emulation",
     ("Crypto/Protocols/UC",)),
    ("dhkem", "DH-KEM & Key Exchange", "Hashed ElGamal KEM, CDH/DDH key exchange & AKE",
     ("Crypto/Computational/DiffieHellman", "Crypto/Computational/KeyExchange",
      "Crypto/Computational/AuthenticatedKeyExchange")),
    ("cramer-shoup", "Cramer–Shoup", "Standard-model IND-CCA2 public-key encryption from DDH",
     ("Crypto/Computational/CramerShoup",)),
    ("paillier", "Paillier", "Additively homomorphic encryption from composite residuosity (DCR)",
     ("Crypto/Computational/Paillier", "Crypto/Computational/CompositeResiduosity")),
    ("elgamal", "ElGamal & Naor–Reingold", "Group-based IND-CPA encryption & DDH pseudorandom functions",
     ("Crypto/Computational/ElGamal", "Crypto/Computational/NaorReingold")),
    ("schnorr", "Schnorr, Sigma & Zero Knowledge", "Sigma protocols, Fiat–Shamir, Schnorr signatures & ZK",
     ("Crypto/Computational/Schnorr", "Crypto/Protocols/SigmaProtocol",
      "Crypto/Computational/ZeroKnowledge", "Crypto/Computational/ChaumPedersen")),
    ("fri", "FRI, BCS & Poly Commitments", "Reed–Solomon proximity, BCS ROM transform & commitments",
     ("Crypto/Protocols/FRI", "Crypto/Protocols/BCS", "Crypto/Protocols/PolynomialCommitment")),
    ("vole", "VOLE & FAEST / VOLE-in-the-Head", "VOLE consistency checks, ROM/ICM extractors & FAEST",
     ("Crypto/Protocols/VOLE", "Crypto/Protocols/FAEST")),
    ("anon-tokens", "Anonymous Tokens & UOV", "Privacy Pass / OPRF / PoMFRIT / ACT-MQ & oil-and-vinegar",
     ("Crypto/Protocols/AnonymousToken", "Crypto/Protocols/OPRF", "Crypto/Protocols/UOV",
      "Crypto/Computational/SNOVA")),
]

_SECURITY_NAME_RE = re.compile(
    r"(?:indcpa|indcca|euf|suf|unforge|secure|security|binding|hiding|sound|zeroKnowledge|hvzk|"
    r"emulates|pseudorandom|oneWay|hardCore|collisionResistant|targetCollision|indistinguishable|"
    r"prvSim|prvInd|obvSim|obvInd|autSecure|privac|extract|simulat)",
    re.IGNORECASE,
)
_CRYPTO_THM_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s*)*(?:public\s+)?theorem\s+([A-Za-z_][A-Za-z0-9_.']*)"
    r"([^:=]*?:\s*.*?)(?::=\s*by\b|:=)",
    re.MULTILINE | re.DOTALL,
)


def _strip_md(cell: str) -> str:
    s = _MD_LINK_RE.sub(r"\1", cell)
    return re.sub(r"\s+", " ", s).strip()


def _parse_nonvacuity(cell: str) -> list[dict]:
    if not cell or cell.strip() in ("—", "-"):
        return []
    out: list[dict] = []
    # Extract test file link(s) + quoted theorem identifiers.
    links = [(m.group(1), m.group(2)) for m in _MD_LINK_RE.finditer(cell)]
    decls = [c for c in _CODE_SPAN_RE.findall(cell) if not c.endswith(".lean")]
    for idx, (label, target) in enumerate(links):
        rel = re.sub(r"^(?:\.\./)+", "", target)
        out.append({
            "file": label,
            "path": rel,
            "theorems": decls if len(links) == 1 else (decls[idx:idx + 1] if idx < len(decls) else []),
        })
    return out


def parse_assumptions_md(text: str, bib: dict[str, dict]) -> tuple[list[dict], list[dict]]:
    """Parse `assumptions.md` into `(assumptions, section_summaries)` covering all `##` sections."""
    assumptions: list[dict] = []
    sections: list[dict] = []
    cur_sec: dict | None = None
    in_table = False

    for ln, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        if line.startswith("## "):
            title = line[3:].strip()
            cur_sec = {"title": title, "line": ln, "count": 0, "proseItems": []}
            sections.append(cur_sec)
            in_table = False
            continue
        if cur_sec is None:
            continue
        if line.startswith("| Assumption |"):
            in_table = True
            continue
        if in_table and line.startswith("|---"):
            continue
        if in_table and line.startswith("| `"):
            # Split unescaped pipes.
            parts = [c.strip() for c in re.split(r"(?<!\\)\|", line)[1:-1]]
            if len(parts) < 5:
                continue
            name = parts[0].strip().strip("`")
            status_raw = parts[1].strip()
            status = status_raw.split()[0].lower()
            source_raw = parts[2].strip()
            dev_raw = parts[3].strip()
            nonvac_raw = parts[4].strip()
            row_lower = line.lower()
            locator_unverified = "locator not verified" in row_lower
            status_pending = "status pending" in row_lower
            nonvac = _parse_nonvacuity(nonvac_raw)
            cites = common.extract_citations(source_raw + " " + dev_raw, bib)
            assumptions.append({
                "id": name,
                "section": cur_sec["title"],
                "status": status if status in ("standard", "novel", "vocabulary") else "other",
                "locatorVerified": not locator_unverified and status == "standard",
                "locatorUnverified": locator_unverified,
                "statusPending": status_pending,
                "source": _strip_md(source_raw),
                "citations": cites,
                "deviations": _strip_md(dev_raw),
                "nonvacuity": nonvac,
                "hasNonvacuity": bool(nonvac),
                "line": ln,
                "module": "",
                "defLine": None,
                "apiHref": "",
                "theorems": [],
                "flagships": [],
            })
            cur_sec["count"] += 1
            continue
        if line and not line.startswith("|"):
            in_table = False
            bm = re.match(r"^-\s+\*\*([^*]+)\*\*\s*(.*)$", line)
            if bm and cur_sec["count"] == 0:
                cur_sec["proseItems"].append({
                    "title": bm.group(1).rstrip(":"),
                    "summary": _strip_md(bm.group(2)),
                    "line": ln,
                })
    return assumptions, sections


def _load_json_dict(path: Path) -> dict:
    if not path.is_file():
        return {}
    return json.loads(path.read_text(encoding="utf-8"))


def _match_flagships(rel: str) -> list[str]:
    return [fid for fid, _, _, pats in FLAGSHIPS if any(p in rel for p in pats)]


def extract(repo: Path, doc_index: common.DocIndex, bib: dict[str, dict]) -> dict:
    """Build the full cryptographic assumptions & security-theorem atlas payload."""
    md_path = repo / ASSUMPTIONS_REL
    md_text = md_path.read_text(encoding="utf-8", errors="replace") if md_path.is_file() else ""
    assumptions, sections = parse_assumptions_md(md_text, bib)
    by_id = {a["id"]: a for a in assumptions}

    premises_bl = _load_json_dict(repo / PREMISES_BASELINE_REL)
    reductions_bl = _load_json_dict(repo / REDUCTIONS_BASELINE_REL)

    # Index baseline entries by module and preserve full qualified names so distinct sibling
    # declarations with the same final segment (e.g. `Realizes.compose_trans` vs
    # `RealizesWithin.compose_trans`) do not collide.
    premise_by_mod: dict[str, list[dict]] = {}
    for full_name, info in premises_bl.items():
        premise_by_mod.setdefault(info.get("module", ""), []).append({
            "decl": full_name,
            "premises": info.get("premises", []),
            "why": info.get("why", ""),
        })

    def _match_premise_flag(rel: str, ns: str, tname: str, file_qnames: set[str]) -> dict | None:
        cands = premise_by_mod.get(rel)
        if not cands:
            return None
        qname = f"{ns}.{tname}" if ns else tname
        for rec in cands:
            if rec["decl"] == qname or rec["decl"].endswith("." + qname):
                return rec
        # Respect explicit qualifiers on `tname` (e.g. `RealizesWithin.compose_trans`).
        hits = [
            rec for rec in cands
            if (rec["decl"] == tname or rec["decl"].endswith("." + tname))
            and rec["decl"] not in file_qnames
        ]
        return hits[0] if len(hits) == 1 else None
    red_by_mod: dict[str, list[dict]] = {}
    red_by_headline: dict[str, list[dict]] = {}
    for full_name, info in reductions_bl.items():
        rec = {
            "decl": full_name,
            "short": full_name.rsplit(".", 1)[-1],
            "module": info.get("module", ""),
            "kind": info.get("kind", ""),
            "certificate": info.get("certificate", ""),
            "headline": info.get("headline", ""),
            "why": info.get("why", "")[:260] + ("…" if len(info.get("why", "")) > 260 else ""),
        }
        red_by_mod.setdefault(rec["module"], []).append(rec)
        if rec["headline"]:
            red_by_headline.setdefault(rec["headline"].rsplit(".", 1)[-1], []).append(rec)

    # Build token lookups for assumption names. Distinguish unique short names from overloaded
    # short names (`Encryption.INDCPA` vs `SymmetricCipher.INDCPA`, `Protocols.ROMSignature.EUFCMA`
    # vs `SignatureScheme.EUFCMA`, `PrimeOrderGroupFamily.DDH` vs `CyclicGroupFamily.DDH`) using
    # the innermost namespace segment rather than broad prefixes like `Protocols`.
    short_counts: dict[str, int] = {}
    suf2_counts: dict[str, int] = {}
    for aid in by_id:
        parts = aid.split(".")
        sh = parts[-1]
        short_counts[sh] = short_counts.get(sh, 0) + 1
        if len(parts) >= 2:
            s2 = ".".join(parts[-2:])
            suf2_counts[s2] = suf2_counts.get(s2, 0) + 1

    exact_map: dict[str, str] = {}
    unique_proj_shorts: dict[str, str] = {}  # `F.CDH` / `E.PRP` -> assumption_id
    ambig_shorts: dict[str, list[tuple[str, str]]] = {}  # short -> [(innermost_qual, aid)]
    for aid in by_id:
        parts = aid.split(".")
        sh = parts[-1]
        exact_map[aid] = aid
        if len(parts) >= 2:
            s2 = ".".join(parts[-2:])
            if suf2_counts[s2] == 1:
                exact_map.setdefault(s2, aid)
            if short_counts[sh] == 1 and len(sh) >= 2 and sh not in _QUALIFIED_ONLY_SHORTS:
                exact_map.setdefault(sh, aid)
                unique_proj_shorts[sh] = aid
            elif short_counts[sh] > 1:
                # Innermost namespace qualifier (e.g. `ROMSignature`, `WordPKE`, `SymmetricCipher`).
                ambig_shorts.setdefault(sh, []).append((parts[-2], aid))
        else:
            if short_counts[sh] > 1:
                # Top-level assumption sharing its short name with a namespaced variant (`OneWay`).
                ambig_shorts.setdefault(sh, []).append(("", aid))

    all_word_re = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)\b")
    type_binder_re = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(?:Type|Sort)\b")

    def _strip_crypto_prefix(qname: str) -> str:
        for pref in ("Cslib.Crypto.", "Cslib."):
            if qname.startswith(pref):
                return qname[len(pref):]
        return qname

    def _resolve_ambig(sh: str, tok_parts: list[str], ns_segs: list[str],
                       sig: str, file_quals: set[str]) -> str | None:
        cands = ambig_shorts.get(sh, [])
        # 1. Explicit qualifier inside the token itself (`ROMSignature.EUFCMA`).
        if len(tok_parts) >= 2:
            parent = tok_parts[-2]
            for qual, cid in cands:
                if qual and parent == qual:
                    return cid
        # 2. Enclosing Lean namespace (`namespace Cslib.Crypto.SymmetricCipher`).
        for qual, cid in cands:
            if qual and qual in ns_segs:
                return cid
        # 3. Dot-projection on a typed variable (`F.DDH`, `S.EUFCMA`, `M.SUFCMA`): disambiguate
        #    only when a unique candidate's innermost qualifier occurs in the signature or file.
        if len(tok_parts) >= 2:
            sig_hits = [cid for qual, cid in cands if qual and re.search(rf"\b{re.escape(qual)}\b", sig)]
            if len(sig_hits) == 1:
                return sig_hits[0]
            file_hits = [cid for qual, cid in cands if qual and qual in file_quals]
            if len(file_hits) == 1:
                return file_hits[0]
            return None
        # 4. Bare unqualified token (`OneWay`, `ComputationallyIndistinguishable`): match the
        #    top-level assumption if one exists, else a unique qualifier present in `sig`.
        for qual, cid in cands:
            if qual == "":
                return cid
        sig_hits = [cid for qual, cid in cands if qual and re.search(rf"\b{re.escape(qual)}\b", sig)]
        return sig_hits[0] if len(sig_hits) == 1 else None

    all_ambig_quals = {q for lst in ambig_shorts.values() for q, _ in lst if q}
    ambig_qual_re = (
        re.compile(r"\b(" + "|".join(sorted(map(re.escape, all_ambig_quals))) + r")\b")
        if all_ambig_quals else None
    )

    def find_referenced_assumptions(sig: str, ns_segs: list[str], file_quals: set[str]) -> list[str]:
        hits: list[str] = []
        type_params = set(type_binder_re.findall(sig))
        for tok in all_word_re.findall(sig):
            if tok in type_params:
                continue
            stripped = _strip_crypto_prefix(tok)
            if stripped in by_id:
                if stripped not in hits:
                    hits.append(stripped)
                continue
            parts = stripped.split(".")
            # Check exact 3- and 2-segment suffixes before bare short names.
            matched: str | None = None
            for k in (3, 2):
                if len(parts) >= k:
                    suf = ".".join(parts[-k:])
                    if suf in exact_map:
                        matched = exact_map[suf]
                        break
            if matched is None:
                last = parts[-1]
                if len(parts) == 1 and last in exact_map and last not in ambig_shorts:
                    matched = exact_map[last]
                elif len(parts) >= 2 and last in unique_proj_shorts:
                    # Dot projection such as `F.CDH` or `E.PRP`.
                    matched = unique_proj_shorts[last]
                elif last in ambig_shorts:
                    matched = _resolve_ambig(last, parts, ns_segs, sig, file_quals)
            if matched and matched not in hits:
                hits.append(matched)
        return hits

    # Resolve assumption API links and scan `CslibFrontier/Crypto/` for definitions + security theorems.
    crypto_root = repo / "CslibFrontier" / "Crypto"
    theorems: list[dict] = []
    flagship_data: dict[str, dict] = {
        fid: {
            "id": fid, "name": name, "desc": desc,
            "modules": 0, "theorems": [], "assumptions": set(),
            "premiseFlags": 0, "reductionGaps": 0, "certifiedReductions": 0,
        }
        for fid, name, desc, _ in FLAGSHIPS
    }

    def_re = re.compile(
        r"^(?:@\[[^\]]+\]\s*)*(?:public\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure)\s+"
        r"([A-Za-z_][A-Za-z0-9_.']*)",
        re.MULTILINE,
    )

    if crypto_root.is_dir():
        for path in sorted(crypto_root.rglob("*.lean")):
            rel = str(path.relative_to(repo))
            text = path.read_text(encoding="utf-8", errors="replace")
            fships = _match_flagships(rel)
            for fid in fships:
                flagship_data[fid]["modules"] += 1
                for r in red_by_mod.get(rel, []):
                    if r["kind"] == "gap":
                        flagship_data[fid]["reductionGaps"] += 1
                    elif r["kind"] == "via_certified_program":
                        flagship_data[fid]["certifiedReductions"] += 1

            lidx = common.LineIndex(text, track_namespaces=True)
            file_quals = set(ambig_qual_re.findall(text)) if ambig_qual_re else set()

            # Locate assumption definitions using their exact active namespace.
            for dm in def_re.finditer(text):
                line_start = text.rfind("\n", 0, dm.start()) + 1
                if "private " in text[line_start:dm.start() + 20]:
                    continue
                dname = dm.group(1)
                ns = lidx.namespace_at(dm.start())
                qname = _strip_crypto_prefix(f"{ns}.{dname}" if ns else dname)
                target_id: str | None = None
                if qname in by_id:
                    target_id = qname
                else:
                    # Fallback for deeper module namespaces ending with the exact assumption ID.
                    for k in (3, 2):
                        qparts = qname.split(".")
                        if len(qparts) >= k:
                            suf = ".".join(qparts[-k:])
                            if suf in by_id:
                                target_id = suf
                                break
                if target_id and (not by_id[target_id]["module"] or qname == target_id):
                    # Prefer exact canonical `qname == target_id` match over suffix fallback.
                    if not by_id[target_id]["module"] or by_id[target_id].get("_fallback"):
                        by_id[target_id]["module"] = rel
                        by_id[target_id]["defLine"] = lidx.line_at(dm.start(1))
                        by_id[target_id]["_fallback"] = (qname != target_id)

            # Scan public security theorems referencing inventory assumptions.
            thm_matches = list(_CRYPTO_THM_RE.finditer(text))
            file_qnames: set[str] = set()
            if rel in premise_by_mod:
                for tm in thm_matches:
                    t_ns = lidx.namespace_at(tm.start())
                    t_nm = tm.group(1)
                    file_qnames.add(f"{t_ns}.{t_nm}" if t_ns else t_nm)
            for tm in thm_matches:
                line_start = text.rfind("\n", 0, tm.start()) + 1
                if "private " in text[line_start:tm.start() + 20]:
                    continue
                tname, tsig = tm.group(1), tm.group(2)
                short = tname.rsplit(".", 1)[-1]
                # Keep headline security theorems (avoid trivial `_iff` / `_mono` / `_rfl` plumbing).
                if short.endswith(("_iff", "_rfl", "_eq", "_def", "_apply", "_mono")):
                    continue
                ns = lidx.namespace_at(tm.start())
                prem_flag = _match_premise_flag(rel, ns, tname, file_qnames)
                if not _SECURITY_NAME_RE.search(tname) and not prem_flag:
                    continue
                ns_segs = _strip_crypto_prefix(ns).split(".") if ns else []
                refs = find_referenced_assumptions(tsig, ns_segs, file_quals)
                # Also surface flagship ROM/ICM soundness & EUF headline theorems even when they
                # are unconditional/information-theoretic (explicitly recording `assumptions: []`).
                is_flagship_sound = bool(fships) and bool(
                    re.search(r"(?:soundness|sound_bound|sufCma|eufCma|indCPA|indCCA|security|secure_)", short, re.IGNORECASE)
                )
                if not refs and not prem_flag and not is_flagship_sound:
                    continue
                is_step = ("_of_reduction" in short or "Ideal" in short or "ideal" in short)
                lno = lidx.line_at(tm.start(1))
                full_t, api_href = doc_index.resolve(rel, tname)
                red_notes = red_by_headline.get(short, [])
                has_red_gap = any(r["kind"] == "gap" for r in red_notes)
                has_cert_red = any(r["kind"] == "via_certified_program" for r in red_notes)
                tid = len(theorems)
                trec = {
                    "id": tid,
                    "decl": full_t,
                    "short": tname,
                    "module": rel,
                    "line": lno,
                    "apiHref": api_href,
                    "assumptions": refs,
                    "flagships": fships,
                    "isStep": is_step,
                    "premiseFlag": prem_flag,
                    "reductionGap": has_red_gap,
                    "certifiedReduction": has_cert_red,
                }
                theorems.append(trec)
                for aid in refs:
                    by_id[aid]["theorems"].append(tid)
                    for fid in fships:
                        by_id[aid]["flagships"].append(fid)
                        flagship_data[fid]["assumptions"].add(aid)
                for fid in fships:
                    flagship_data[fid]["theorems"].append(tid)
                    if prem_flag:
                        flagship_data[fid]["premiseFlags"] += 1

    # Finalize assumption API links, clean internal marker, and deduplicate flagship tags.
    for a in assumptions:
        a.pop("_fallback", None)
        a["flagships"] = sorted(set(a["flagships"]))
        a["theoremCount"] = len(a["theorems"])
        full_a, href = doc_index.resolve(a["module"] or None, f"Cslib.Crypto.{a['id']}")
        if not href and a["id"]:
            full_a, href = doc_index.resolve(a["module"] or None, a["id"])
        a["apiHref"] = href
        a["fullDecl"] = full_a

    flagships_out = []
    for fid, _, _, _ in FLAGSHIPS:
        fd = flagship_data[fid]
        aids = sorted(fd["assumptions"])
        statuses = {"standard": 0, "novel": 0, "vocabulary": 0}
        for aid in aids:
            st = by_id[aid]["status"]
            if st in statuses:
                statuses[st] += 1
        flagships_out.append({
            "id": fd["id"],
            "name": fd["name"],
            "desc": fd["desc"],
            "modules": fd["modules"],
            "theoremIds": fd["theorems"][:80],
            "theoremCount": len(fd["theorems"]),
            "assumptions": aids,
            "statusBreakdown": statuses,
            "premiseFlags": fd["premiseFlags"],
            "reductionGaps": fd["reductionGaps"],
            "certifiedReductions": fd["certifiedReductions"],
        })

    # Compact reduction-witness baseline summary for honest display.
    red_counts: dict[str, int] = {}
    red_gaps_sample: list[dict] = []
    for full_name, info in sorted(reductions_bl.items()):
        k = info.get("kind", "other")
        red_counts[k] = red_counts.get(k, 0) + 1
        if k == "gap":
            red_gaps_sample.append({
                "decl": full_name,
                "module": info.get("module", ""),
                "why": info.get("why", ""),
            })

    return {
        "inventoryPath": ASSUMPTIONS_REL,
        "assumptions": assumptions,
        "sections": sections,
        "theorems": theorems,
        "flagships": flagships_out,
        "baselines": {
            "premisesPath": PREMISES_BASELINE_REL,
            "premisesTotal": len(premises_bl),
            "reductionsPath": REDUCTIONS_BASELINE_REL,
            "reductionsTotal": len(reductions_bl),
            "reductionsByKind": red_counts,
            "reductionGaps": red_gaps_sample,
        },
        "stats": {
            "assumptions": len(assumptions),
            "sections": len(sections),
            "standard": sum(1 for a in assumptions if a["status"] == "standard"),
            "novel": sum(1 for a in assumptions if a["status"] == "novel"),
            "vocabulary": sum(1 for a in assumptions if a["status"] == "vocabulary"),
            "locatorVerified": sum(1 for a in assumptions if a["locatorVerified"]),
            "locatorUnverified": sum(1 for a in assumptions if a["locatorUnverified"]),
            "withNonvacuity": sum(1 for a in assumptions if a["hasNonvacuity"]),
            "securityTheorems": len(theorems),
            "flaggedTheorems": sum(1 for t in theorems if t["premiseFlag"]),
            "flagships": len(flagships_out),
        },
    }
