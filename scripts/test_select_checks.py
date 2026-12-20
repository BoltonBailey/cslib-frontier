"""Regressions for scheduling expensive CI on the exact validation diff."""

import ast
from contextlib import chdir
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from scripts.ci import run_python_tests, select_checks


class SelectionTests(unittest.TestCase):
    def test_event_and_paths(self):
        classify = select_checks.classify
        for path in ("policy/review.md", "results/arora-barak.md", "ROADMAP.md",
                     "CITATION.cff", "NOTICE", "LICENSE", "CLAUDE.md",
                     "CslibFrontier/Crypto/AGENTS.md",
                     "CslibFrontier/Crypto/Protocols/UC/AGENTS.md",
                     "manual/README.md", "manual/workflows/contributing.md",
                     "manual/AGENT_OPERATORS.md", "manual/sources.md",
                     "manual/sources/crypto.md",
                     "scripts/cslib_check.py", "scripts/test_cslib_check.py",
                     "scripts/pr_coach.py", "scripts/test_pr_coach.py",
                     "scripts/check_quality_pass.py", "scripts/test_check_quality_pass.py",
                     "scripts/check_timem.py"):
            with self.subTest(skip_pr=path):
                self.assertEqual(classify("pull_request", [path]), (False, False, False))
                self.assertEqual(classify("merge_group", [path]), (True, False, False))
        for path in ("CslibFrontier/Algorithms/Example.lean", "CslibFrontierTests/A.lean",
                     "CslibFrontierTests/KiCad/NetlistSubckt.lean",
                     "CslibFrontierResults/Entries/FGLSS.lean", "CslibFrontierResults.lean",
                     "CslibFrontier.lean", "references.bib",
                     "manual/programs-crypto-and-probability/assumptions.md"):
            with self.subTest(lean_only=path):
                self.assertEqual(classify("pull_request", ["README.md", path]), (True, False, False))
                self.assertEqual(classify("merge_group", ["README.md", path]), (True, False, False))
        self.assertEqual(classify("pull_request", ["manual/README.md", "tools/cache-origin/main.go"]),
                         (True, True, True))
        self.assertEqual(classify("pull_request", ["CslibFrontierResults/Registry.lean"]),
                         (True, False, True))
        for tool in ("Cdcl", "LratCheck", "SqlEval", "PBGraph", "VeriPBElab"):
            for event in ("pull_request", "merge_group"):
                self.assertEqual(classify(event, [f"scripts/{tool}.lean"]), (True, True, True))
        for path in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                     "tools/cache-origin/main.go", "scripts/test_cache_dashboard_frontend.cjs",
                     "scripts/check_hygiene.py", "scripts/check_sig_unchanged.py",
                     "scripts/check_hardness_assumptions.py", "scripts/check_changed_files.py",
                     "scripts/lean_source.py", "scripts/bib_loader.py",
                     "scripts/unknown_new_helper.py",
                     "manual/data/build_latex.py", "manual/data/notes.md",
                     "manual/workflows/data/models-excerpts.json",
                     "guide/Guide/Example.lean", ".github/workflows/lean_action_ci.yml",
                     "policy/nested/unknown.md",
                     "CslibFrontier/AGENTS.md",
                     "CslibFrontier/Crypto/notes.md",
                     "CslibFrontier/../AGENTS.md"):
            with self.subTest(fail_closed=path):
                self.assertEqual(classify("pull_request", ["README.md", path]), (True, True, True))
                self.assertEqual(classify("merge_group", ["README.md", path]), (True, True, True))
        for path in ("CslibFrontier/Crypto/AGENTS.md",
                     "CslibFrontier/Crypto/Protocols/UC/AGENTS.md"):
            self.assertTrue(select_checks.is_subtree_agents_md(path))
        for path in ("AGENTS.md", "policy/AGENTS.md", "roadmap/x/AGENTS.md",
                     "CslibFrontier/AGENTS.md", "CslibFrontier/bad-dir/AGENTS.md",
                     "CslibFrontier/Crypto/notes.md", "CslibFrontier/../AGENTS.md"):
            self.assertFalse(select_checks.is_subtree_agents_md(path))
        for event in ("push", "workflow_dispatch", "other"):
            self.assertEqual(classify(event, ["README.md"]), (True, True, True))
        self.assertEqual(classify("pull_request", []), (True, True, True))

    def test_source_only_scripts_disjoint_from_lean_and_origin_jobs(self):
        """AST + YAML closure invariant: allowlisted source-only scripts are never executed
        or transitively imported by `lean-checks` or `cache-origin-checks`, exist on disk,
        and any allowlisted `test_*.py` module is discovered by `source-checks`."""
        repo = Path(__file__).resolve().parents[1]
        scripts_dir = repo / "scripts"
        py_scripts = {
            f"scripts/{p.relative_to(scripts_dir).as_posix()}"
            for p in scripts_dir.rglob("*.py")
            if "__pycache__" not in p.parts
        }

        allowlisted = select_checks._SOURCE_ONLY_SCRIPT_PATHS
        self.assertTrue(allowlisted, "expected non-empty _SOURCE_ONLY_SCRIPT_PATHS")
        for rel in sorted(allowlisted):
            self.assertTrue(rel.startswith("scripts/") and rel.endswith(".py"), rel)
            self.assertEqual(rel.count("/"), 1, f"must be top-level scripts/*.py: {rel}")
            self.assertNotIn("..", rel)
            self.assertIn(rel, py_scripts, f"stale path in _SOURCE_ONLY_SCRIPT_PATHS: {rel}")
            self.assertTrue(select_checks.source_only_script_path(rel), rel)
            self.assertEqual(select_checks.classify("pull_request", [rel]), (False, False, False))
            self.assertEqual(select_checks.classify("merge_group", [rel]), (True, False, False))
            self.assertEqual(select_checks.classify("push", [rel]), (True, True, True))

        wf = (repo / ".github/workflows/lean_action_ci.yml").read_text(encoding="utf-8")
        jobs_match = re.search(r"(?m)^jobs:\s*$", wf)
        self.assertIsNotNone(jobs_match, "expected `jobs:` section in lean_action_ci.yml")
        jobs_section = wf[jobs_match.end():]
        jobs = re.split(r"(?m)^  ([a-z0-9_-]+):\s*$", jobs_section)
        job_map = {jobs[i]: jobs[i + 1] for i in range(1, len(jobs), 2)}

        sh_scripts = {
            f"scripts/{p.relative_to(scripts_dir).as_posix()}"
            for p in scripts_dir.rglob("*.sh")
        }
        basename_to_paths: dict[str, set[str]] = {}
        for p in py_scripts:
            basename_to_paths.setdefault(Path(p).name, set()).add(p)

        def extract_script_refs(text: str, *, allow_basenames: bool = False) -> tuple[set[str], set[str]]:
            py_found: set[str] = set()
            sh_found: set[str] = set()
            for line in text.splitlines():
                if line.lstrip().startswith("#"):
                    continue
                for m in re.finditer(r"scripts/(?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_.-]+\.py", line):
                    if m.group(0) in py_scripts:
                        py_found.add(m.group(0))
                for m in re.finditer(r"scripts/(?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_.-]+\.sh", line):
                    if m.group(0) in sh_scripts:
                        sh_found.add(m.group(0))
                for m in re.finditer(r"\bscripts\.([A-Za-z0-9_.]+)", line):
                    parts = m.group(1).split(".")
                    for k in range(len(parts), 0, -1):
                        cand = "scripts/" + "/".join(parts[:k]) + ".py"
                        if cand in py_scripts:
                            py_found.add(cand)
                            break
                for m in re.finditer(r"\b(test_[A-Za-z0-9_]+)\b", line):
                    cand = f"scripts/{m.group(1)}.py"
                    if cand in py_scripts:
                        py_found.add(cand)
                if allow_basenames:
                    for m in re.finditer(r"([A-Za-z0-9_]+\.py)\b", line):
                        py_found.update(basename_to_paths.get(m.group(1), ()))
            return py_found, sh_found

        rpb_tree = ast.parse((repo / "scripts/ci/run_post_build.py").read_text(encoding="utf-8"))
        rpb_scripts = {
            node.value
            for node in ast.walk(rpb_tree)
            if isinstance(node, ast.Constant)
            and isinstance(node.value, str)
            and node.value in py_scripts
        }

        mod_to_paths: dict[str, set[str]] = {}
        for p in sorted(py_scripts):
            rel_mod = p[len("scripts/"):-3]
            dotted = rel_mod.replace("/", ".")
            keys = {dotted, f"scripts.{dotted}"}
            if "/" not in rel_mod:
                keys.add(rel_mod)
            elif rel_mod.startswith("cache/"):
                keys.add(rel_mod[len("cache/"):])
            elif rel_mod.startswith("ci/"):
                keys.add(rel_mod[len("ci/"):])
            for key in keys:
                mod_to_paths.setdefault(key, set()).add(p)

        monitored_jobs = (
            "select-checks",
            "cold-cache-gate",
            "lean-checks",
            "cache-origin-checks",
            "prune-lake-caches",
            "publish-gcs-cache",
            "publish-bump-cache",
            "publish-mit-cache",
        )
        seeds: set[str] = set(rpb_scripts)
        sh_queue: set[str] = set()
        for jname in monitored_jobs:
            if jname in job_map:
                jpy, jsh = extract_script_refs(job_map[jname])
                seeds.update(jpy)
                sh_queue.update(jsh)

        # Follow shell wrappers executed by monitored jobs (e.g. `scripts/cache/get-missing.sh`).
        sh_seen: set[str] = set()
        sh_stack = sorted(sh_queue)
        while sh_stack:
            sh_rel = sh_stack.pop()
            if sh_rel in sh_seen:
                continue
            sh_seen.add(sh_rel)
            sh_text = (repo / sh_rel).read_text(encoding="utf-8")
            spy, ssh = extract_script_refs(sh_text, allow_basenames=True)
            seeds.update(spy)
            for nxt in ssh:
                if nxt not in sh_seen:
                    sh_stack.append(nxt)

        seen = set(seeds)
        stack = sorted(seeds)
        while stack:
            cur = stack.pop()
            cur_pkg = Path(cur).with_suffix("").parts[:-1]  # e.g. ('scripts', 'ci')
            tree = ast.parse((repo / cur).read_text(encoding="utf-8"))
            imports: set[str] = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        imports.add(alias.name)
                elif isinstance(node, ast.ImportFrom):
                    if node.level > 0:
                        # Resolve relative import against `cur`'s package.
                        up = node.level - 1
                        base_parts = cur_pkg[:len(cur_pkg) - up] if up < len(cur_pkg) else ()
                        prefix = ".".join(base_parts)
                        if node.module:
                            full_mod = f"{prefix}.{node.module}" if prefix else node.module
                            imports.add(full_mod)
                            for alias in node.names:
                                imports.add(f"{full_mod}.{alias.name}")
                        else:
                            for alias in node.names:
                                imports.add(f"{prefix}.{alias.name}" if prefix else alias.name)
                    elif node.module:
                        imports.add(node.module)
                        for alias in node.names:
                            imports.add(f"{node.module}.{alias.name}")
                elif (cur != "scripts/ci/select_checks.py"
                      and isinstance(node, ast.Constant)
                      and isinstance(node.value, str)):
                    val = node.value
                    cands: set[str] = set()
                    if val in py_scripts:
                        cands.add(val)
                    elif val.endswith(".py") and "/" not in val and val in basename_to_paths:
                        cands.update(basename_to_paths[val])
                    elif val in mod_to_paths and cur.startswith("scripts/test_"):
                        cands.update(mod_to_paths[val])
                    for target in cands:
                        if target not in seen:
                            seen.add(target)
                            stack.append(target)
            for imp in imports:
                for key in (imp, imp.rsplit(".", 1)[0]):
                    for target in mod_to_paths.get(key, ()):
                        if target not in seen:
                            seen.add(target)
                            stack.append(target)

        # Sanity-check that dynamic importlib / shell-wrapped / cold-cache scripts are tracked.
        for must_track in (
            "scripts/diff_test_sat.py",
            "scripts/diff_test_sql.py",
            "scripts/ci/cold_cache_gate.py",
            "scripts/cache/restore.py",
        ):
            self.assertIn(must_track, seen, f"closure missed required script {must_track}")

        overlap = sorted(allowlisted & seen)
        self.assertEqual(
            overlap, [],
            f"_SOURCE_ONLY_SCRIPT_PATHS overlaps lean-checks/cache-origin-checks closure: {overlap}",
        )

        # Every allowlisted test_*.py must be discovered by `source-checks` (`run_python_tests.py`).
        discovered = {
            f"scripts/{p.relative_to(scripts_dir).as_posix()}"
            for _, p in run_python_tests.discover_modules(scripts_dir)
        }
        allowlisted_tests = {p for p in allowlisted if Path(p).name.startswith("test_")}
        self.assertTrue(
            allowlisted_tests <= discovered,
            f"un-discovered tests in _SOURCE_ONLY_SCRIPT_PATHS: {sorted(allowlisted_tests - discovered)}",
        )

    def test_web_only_paths(self):
        classify = select_checks.classify
        web_paths = (
            "tools/class_inclusions/zoo.js",
            "tools/class_inclusions/.gitignore",
            "tools/maps/build.py",
            "tools/maps/site/maps.js",
            "tools/playground/site/sat.js",
            "tools/playground/test_engines.cjs",
            "tools/stats/dashboard.js",
            "tools/stats/install-tokei.sh",
            "tools/viz/build.py",
            "tools/viz/site/atlas.js",
            "docbuild/404.html",
            "scripts/site_pages.py",
            "scripts/site_search.py",
            "scripts/site_shell.py",
            "scripts/site_workflows.py",
            "scripts/test_site_shell.py",
            "scripts/check_site_browser.py",
            "scripts/test_check_site_browser.py",
            "scripts/check_docs.py",
            "scripts/test_check_docs.py",
            ".github/workflows/class_inclusions.yml",
            ".github/workflows/maps.yml",
            ".github/workflows/playground.yml",
            ".github/workflows/viz.yml",
            ".github/workflows/stats.yml",
            ".github/workflows/docs.yml",
            ".github/workflows/site-smoke.yml",
        )
        for path in web_paths:
            with self.subTest(path=path):
                self.assertTrue(select_checks.web_only_path(path))
                self.assertEqual(classify("pull_request", [path]), (False, False, False))
                self.assertEqual(classify("merge_group", [path]), (True, False, False))
        # Mixed prose + manual + web + source-only script stays lean-skipped on pull_request
        # and runs lean on merge_group.
        mixed = [
            "README.md", "policy/review.md", "manual/workflows/contributing.md",
            "tools/viz/site/atlas.js", "scripts/site_shell.py",
            "scripts/cslib_check.py", "scripts/test_cslib_check.py",
        ]
        self.assertEqual(classify("pull_request", mixed), (False, False, False))
        self.assertEqual(classify("merge_group", mixed), (True, False, False))
        # Mixed web + Lean library module runs Lean while still skipping origin and tooling.
        self.assertEqual(
            classify("pull_request", ["tools/maps/build.py", "CslibFrontier/Algorithms/Example.lean"]),
            (True, False, False),
        )
        self.assertEqual(
            classify("merge_group", ["scripts/site_shell.py", "CslibFrontier/Algorithms/Example.lean"]),
            (True, False, False),
        )
        # Non-PR/merge_group events still fail closed for web-only paths.
        for event in ("push", "workflow_dispatch", "other"):
            self.assertEqual(classify(event, ["scripts/site_shell.py"]), (True, True, True))
        # Lean files, cache-origin, traversal, docbuild pins, and other workflows stay fail-closed.
        rejected = (
            "tools/viz/LeanDecls.lean",
            "tools/viz/LeanDecls.LEAN",
            "tools/viz/site/Extra.lean",
            "tools/class_inclusions/Extra.lean",
            "tools/cache-origin/main.go",
            "tools/cache-origin/dashboard/app.js",
            "tools/other/build.py",
            "tools/viz_extra/build.py",
            "tools/viz",
            "tools/viz/",
            "tools/viz//build.py",
            "tools/viz/.",
            "tools/viz/./build.py",
            "tools/viz/..",
            "tools/viz/../cache-origin/main.go",
            "tools/viz/site/../build.py",
            "tools/viz/a..b.js",
            "tools/viz/build.py\n",
            "tools/viz/has space.js",
            "docbuild/lakefile.toml",
            "docbuild/lake-manifest.json",
            "docbuild/lean-toolchain",
            "docbuild/docs/references.bib",
            "docbuild/index.html",
            "scripts/site_shell.py.bak",
            "scripts/ci/select_checks.py",
            "scripts/guide.sh",
            ".github/workflows/guide.yml",
            ".github/workflows/manual.yml",
            ".github/workflows/lean_action_ci.yml",
            ".github/workflows/site-smoke.yaml",
            ".github/workflows/docs.yml\n",
        )
        for path in rejected:
            with self.subTest(rejected=path):
                self.assertFalse(select_checks.web_only_path(path))
                self.assertEqual(
                    classify("pull_request", ["tools/viz/build.py", path]), (True, True, True)
                )
                self.assertEqual(
                    classify("merge_group", ["tools/viz/build.py", path]), (True, True, True)
                )

    def test_tracked_web_tool_files_match_unless_lean(self):
        repo = Path(__file__).resolve().parents[1]
        out = subprocess.check_output(
            ["git", "-C", str(repo), "ls-files", "-z", "--",
             "tools/class_inclusions", "tools/maps", "tools/playground",
             "tools/stats", "tools/viz", "tools/cache-origin"],
        )
        paths = [os.fsdecode(p) for p in out.split(b"\0") if p]
        self.assertIn("tools/viz/LeanDecls.lean", paths)
        for rel in paths:
            expected = not rel.startswith("tools/cache-origin/") and not rel.lower().endswith(".lean")
            self.assertEqual(select_checks.web_only_path(rel), expected, rel)

    def test_main_writes_all_outputs_and_fails_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp, "github_output")
            event_file = Path(tmp, "event.json")
            event_file.write_text(json.dumps({"pull_request": {"head": {"sha": "deadbeef"}}}))
            with patch.dict(os.environ, {
                "GITHUB_EVENT_NAME": "pull_request",
                "GITHUB_EVENT_PATH": str(event_file),
                "GITHUB_SHA": "deadbeef",
                "GITHUB_OUTPUT": str(out),
                "FORCE_FULL_CI": "1",
            }, clear=False):
                select_checks.main()
            self.assertEqual(out.read_text(), "lean=true\norigin=true\ntooling=true\n")
            out.write_text("")
            with patch.dict(os.environ, {
                "GITHUB_EVENT_NAME": "pull_request",
                "GITHUB_EVENT_PATH": str(Path(tmp, "missing.json")),
                "GITHUB_SHA": "deadbeef",
                "GITHUB_OUTPUT": str(out),
                "FORCE_FULL_CI": "",
            }, clear=False):
                select_checks.main()
            self.assertEqual(out.read_text(), "lean=true\norigin=true\ntooling=true\n")

    def test_merge_parent_comparison_includes_deleted_and_renamed_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            def git(*args):
                return subprocess.check_output(["git", "-C", tmp, *args], text=True,
                                               stderr=subprocess.DEVNULL).strip()
            git("init", "-b", "main")
            git("config", "user.name", "CI fixture")
            git("config", "user.email", "ci@example.invalid")
            source = Path(tmp, "tool.py")
            source.write_text("tool\n")
            git("add", ".")
            git("commit", "-m", "base")
            base = git("rev-parse", "HEAD")
            git("switch", "-c", "topic")
            git("mv", "tool.py", "README.md")
            git("commit", "-m", "rename")
            head = git("rev-parse", "HEAD")
            git("switch", "main")
            git("merge", "--no-ff", "topic", "-m", "test merge")
            merge = git("rev-parse", "HEAD")
            payload = {"pull_request": {"head": {"sha": head}, "base": {"sha": head}}}
            with chdir(tmp):
                self.assertCountEqual(select_checks.event_paths("pull_request", payload, merge),
                                      ["README.md", "tool.py"])
                payload["pull_request"]["head"]["sha"] = base
                with self.assertRaises(ValueError):
                    select_checks.event_paths("pull_request", payload, merge)
                group = {"merge_group": {"head_sha": merge, "base_sha": base}}
                self.assertCountEqual(select_checks.event_paths("merge_group", group, merge),
                                      ["README.md", "tool.py"])
                group["merge_group"]["head_sha"] = head
                with self.assertRaises(ValueError):
                    select_checks.event_paths("merge_group", group, merge)

    def test_sharded_bib_paths(self):
        self.assertTrue(select_checks.is_bib_path("references.bib"))
        self.assertTrue(select_checks.is_bib_path("bib/crypto.bib"))
        for bad in ("bib/sub/crypto.bib", "bib/.hidden.bib", "bib/.bib", "bib/readme.md", "other.bib"):
            self.assertFalse(select_checks.is_bib_path(bad), bad)
        self.assertEqual(
            select_checks.classify("pull_request", ["bib/crypto.bib"]),
            (True, False, False),
        )
