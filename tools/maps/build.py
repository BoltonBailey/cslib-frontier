#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Build the interactive CS Domain Maps suite (`tools/maps/_site/`, Python 3.11+ stdlib only).

    python3 tools/maps/build.py --output tools/maps/_site [--repo .] [--index declaration-data.bmp]
"""

from __future__ import annotations

import argparse
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import algorithms  # noqa: E402
import blueprints  # noqa: E402
import common  # noqa: E402
import crypto  # noqa: E402
import models  # noqa: E402
import pages  # noqa: E402
import reductions  # noqa: E402


def build_all(repo: Path, output: Path, index_path: Path | None = None,
              results_json: Path | None = None, repo_url: str = common.DEFAULT_REPO_URL,
              strict_models: bool = True) -> dict:
    """Run every domain extractor and write the generated site to `output`."""
    t0 = time.monotonic()
    doc_index = common.DocIndex.load(index_path) if index_path else common.DocIndex.empty()
    bib = common.load_bibliography(repo)
    guide_links = common.load_guide_links(repo)
    reg = common.load_results_json(results_json)

    meta = common.repo_meta(repo, repo_url)
    meta["hasIndex"] = doc_index.loaded
    meta["registeredCount"] = len({v["id"] for v in reg.values()}) if reg else 0

    red = reductions.extract(repo, doc_index, bib, guide_links)
    cry = crypto.extract(repo, doc_index, bib)
    alg = algorithms.extract(repo, doc_index, bib, guide_links)
    mod = models.extract(repo, doc_index, guide_links, strict=strict_models)
    bp = blueprints.extract_blueprints(repo)
    err = blueprints.extract_errata(repo, doc_index)

    # Attach registered-result IDs onto crypto/model/reduction theorems when `--results-json` is given.
    if reg:
        for t in cry["theorems"]:
            hit = reg.get(t["decl"])
            if hit:
                t["result"] = hit
        for b in mod["bridges"]:
            hit = reg.get(b["decl"])
            if hit:
                b["result"] = hit

    written = pages.write_site(output, meta, red, cry, alg, mod, bp, err)
    elapsed = time.monotonic() - t0
    return {
        "elapsed": elapsed,
        "written": len(written),
        "reductions": red["stats"],
        "crypto": cry["stats"],
        "algorithms": alg["stats"],
        "models": mod["stats"],
        "blueprints": bp["stats"],
        "errata": err["stats"],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--output", type=Path, default=HERE / "_site",
                        help="directory to write the generated domain maps into")
    parser.add_argument("--repo", type=Path, default=HERE.parents[1],
                        help="root of the cslib-frontier checkout (default: repository root)")
    parser.add_argument("--index", type=Path, default=None,
                        help="optional doc-gen4 declarations/declaration-data.bmp for exact anchors")
    parser.add_argument("--results-json", type=Path, default=None,
                        help="optional exported results registry JSON for cross-links")
    parser.add_argument("--repo-url", default=common.DEFAULT_REPO_URL,
                        help="GitHub repository URL for source and issue links")
    args = parser.parse_args(argv)
    try:
        summary = build_all(
            repo=args.repo.resolve(),
            output=args.output,
            index_path=args.index,
            results_json=args.results_json,
            repo_url=args.repo_url,
        )
    except ValueError as err:
        print(f"maps: {err}", file=sys.stderr)
        return 1

    print(
        f"wrote {summary['written']} files to {args.output} in {summary['elapsed']:.2f}s | "
        f"problems={summary['reductions']['problems']} edges={summary['reductions']['edges']} "
        f"enc={summary['reductions']['encodings']} | "
        f"assumptions={summary['crypto']['assumptions']} sec_thms={summary['crypto']['securityTheorems']} | "
        f"alg_pkgs={summary['algorithms']['packages']} ({summary['algorithms']['modules']} mods) | "
        f"models={summary['models']['models']} bridges={summary['models']['bridges']} | "
        f"directions={summary['blueprints']['directions']} | errata={summary['errata']['total']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
