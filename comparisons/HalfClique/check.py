"""Build and replay the pinned Walsh proof and both negation applications."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile
import urllib.request
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REV = "8f2c3279476e3a7c042d411281706feb150a0602"
DIGEST = "d7a5fcbb7dc50c9d61f4bde99878c852ce0afd2d8357a5b67667c0e8cf8cedca"
CIRCUIT = "CslibFrontier.Computability.Circuit."
TARGETS = ("Boolean.HalfCliqueNegations", "Boolean.SelectedRows", "Boolean.NegationTransfer.Padding")
CLIENTS = ("WalshSeed", "WalshCertificate", "Check", "NegationTransfer")
NATIVE = (
    "Boolean.SignedTranscript", "Boolean.SignedSampling", "Boolean.SignedMargin",
    "Boolean.PackedNegations", "Boolean.PackedSize", "Boolean.CliqueMatchings",
    "Boolean.CliquePacking", "Boolean.BinaryFieldSimulation", "SpanProgram.SelectedRows",
    "Boolean.NegationTransfer.Basic", "Boolean.NegationTransfer.Lower",
    "Boolean.NegationTransfer.Upper", "Boolean.NegationTransfer.Transfer", *TARGETS,
)


def replay(tmp, env, modules):
    """Export all declarations in the listed modules, including private proofs.

    Lean 4.38's checker takes an export file. Listing the compiled declarations
    lets leanexport restrict the export to these proofs and their dependencies.
    """
    inspect = tmp / "Declarations.lean"
    inspect.write_text("""
import Lean
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for name in args do
    let path ← findOLean name.toName
    let srv := OLeanLevel.adjustFileName path .server
    let priv := OLeanLevel.adjustFileName path .private
    let split ← srv.pathExists
    let files := if split then #[path, srv, priv] else #[path]
    let parts ← readModuleDataParts files
    let some (first, _) := parts[0]? | throw <| IO.userError s!"empty module {name}"
    unless first.isModule == split do
      throw <| IO.userError s!"incomplete module {name}"
    for (data, _) in parts do
      for c in data.constNames do
        unless Syntax.decodeNameLit ("`" ++ c.toString) == some c do
          throw <| IO.userError s!"cannot export name {c} from {name}"
        IO.println c
""", encoding="utf-8")
    names = subprocess.check_output(["lean", "--run", inspect, *modules],
                                    cwd=ROOT, env=env, text=True).splitlines()
    if not names:
        raise SystemExit("No declarations to replay")
    print(f"Replaying {len(modules)} modules and their dependencies", flush=True)
    export = tmp / "walsh.ndjson"
    with export.open("wb") as stream:
        subprocess.run(["leanexport", *modules, "--", *dict.fromkeys(names)],
                       cwd=ROOT, env=env, stdout=stream, check=True)
    with export.open("rb") as stream:
        if not stream.readline() or not stream.readline():
            raise SystemExit("Empty Lean export")
    subprocess.run(["leanchecker", "--from-export", export], cwd=ROOT, env=env, check=True)


def read_sources(source):
    if source:
        return {f"PCProof/{p.name}": p.read_bytes() for p in (source / "PCDAG/PCProof").glob("*.lean")}
    url = f"https://codeload.github.com/shmcg/lifting/tar.gz/{REV}"
    files = {}
    with urllib.request.urlopen(url, timeout=120) as stream, tarfile.open(fileobj=stream, mode="r|gz") as tar:
        for entry in tar:
            name = entry.name.removeprefix(f"lifting-{REV}/PCDAG/")
            if entry.isfile() and re.fullmatch(r"PCProof/\w+\.lean", name):
                files[name] = tar.extractfile(entry).read()
    return files


def check(source, tmp):
    files = read_sources(source)
    digest = hashlib.sha256()
    for path, data in sorted(files.items()):
        digest.update(path.encode() + b"\0" + hashlib.sha256(data).digest())
    if digest.hexdigest() != DIGEST:
        raise SystemExit(f"Unexpected PCDAG source files at {REV}")
    (tmp / "PCProof").mkdir()
    for path, data in files.items():
        (tmp / path).write_bytes(data)
    subprocess.run(["git", "apply", "--directory", str(tmp.relative_to(ROOT)),
                    str(HERE / "toolchain.patch")], cwd=ROOT, check=True)
    subprocess.run(["scripts/build.sh", *(CIRCUIT + m for m in TARGETS), "--wfail", "--iofail"],
                   cwd=ROOT, check=True)
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True)
    path = subprocess.check_output(["lake", "env", "printenv", "PATH"], cwd=ROOT, text=True)
    env = dict(os.environ, LEAN_PATH=str(tmp) + os.pathsep + paths.strip(), PATH=path.strip(),
               LEAN_ABORT_ON_PANIC="1")
    env.setdefault("LEAN_NUM_THREADS", "3")
    deps = {}
    for path in files:
        name = path.removesuffix(".lean").replace("/", ".")
        deps[name] = re.findall(r"^import (PCProof\.\w+)", (tmp / path).read_text(), re.M)
    for name in TopologicalSorter(deps).static_order():
        path = name.replace(".", "/")
        subprocess.run(["lean", "-R", tmp, "-o", tmp / (path + ".olean"), tmp / (path + ".lean")],
                       cwd=ROOT, env=env, check=True)
    (tmp / "HalfClique").mkdir()
    for name in CLIENTS:
        subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                        "-R", HERE.parent, "-o", tmp / f"HalfClique/{name}.olean",
                        HERE / f"{name}.lean"], cwd=ROOT, env=env, check=True)
    replay(tmp, env, [*deps, *("HalfClique." + m for m in CLIENTS), *(CIRCUIT + m for m in NATIVE)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="local shmcg/lifting checkout at the pinned revision")
    args = parser.parse_args()
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temp:
        check(args.source, Path(temp))
