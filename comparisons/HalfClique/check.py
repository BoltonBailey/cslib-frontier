"""Build the pinned Walsh proof, both bridges and the unconditional HALF-CLIQUE theorem."""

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
TARGET = "CslibFrontier.Computability.Circuit.Boolean.HalfCliqueNegations"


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
    subprocess.run(["scripts/build.sh", TARGET, "--wfail", "--iofail"], cwd=ROOT, check=True)
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True)
    env = dict(os.environ, LEAN_PATH=str(tmp) + os.pathsep + paths.strip())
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
    for name in ("WalshSeed", "WalshCertificate", "Check"):
        subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                        "-R", HERE.parent, "-o", tmp / f"HalfClique/{name}.olean",
                        HERE / f"{name}.lean"], cwd=ROOT, env=env, check=True)
    modules = ("SignedTranscript", "SignedSampling", "SignedMargin", "PackedNegations",
               "PackedSize", "CliqueMatchings", "CliquePacking", "HalfCliqueNegations")
    for group in (["PCProof"], ["HalfClique"], [TARGET.rsplit(".", 1)[0] + "." + m for m in modules]):
        subprocess.run(["leanchecker", "-v", *group], cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="local shmcg/lifting checkout at the pinned revision")
    args = parser.parse_args()
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temp:
        check(args.source, Path(temp))
