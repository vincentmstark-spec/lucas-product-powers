"""Rebuild and kernel-check the complete proof in a temporary directory.

Requirements: Python 3.10+, elan, a clean suranyi-lean source tree at the pin below.
With --prebuilt, the dependency oleans must already have been built.
With --fresh, leanchecker also replays imported declarations in a fresh environment.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LIBRARY = "4bed305bd6c6483ccb9302893305b21e50e759c0"
LIBRARY_DIGEST = "ed06d54123ea2d33745633149d8fd9b941881b437048ebcf03832d65a98e0b7f"
STATEMENT_DIGEST = "622753f53ed779d1b9e4431a788186214ab89e1f947ee4e34d3887e2a300364c"
THEOREM = "OMA.S_mo_485037.main"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def verify_target(proof):
    # Recover the original statement file, including its unproved placeholder,
    # as bytes for comparison only. It is never imported by the proof.
    prefix = proof.index("/-!\n# Perfect powers as products")
    cut = proof.index("lemma lucas_eq_L", prefix)
    theorem = proof.index("/-- The conjecture lists", cut)
    body = proof.index("  constructor", theorem)
    end = proof.index("end OMA.S_mo_485037", body)
    source = ("import Mathlib\n\n" + proof[prefix:cut] + proof[theorem:body]
              + "  sorry\n\n" + proof[end:].splitlines()[0] + "\n")
    require(digest(source.encode()) == STATEMENT_DIGEST,
            "The definitions or theorem signature differ from the pinned statement.")
    require(not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b", proof),
            "Unexpected proof keyword.")
    print("Pinned Left to Solve statement reconstructed exactly", STATEMENT_DIGEST, flush=True)


def verify_library(dep):
    configs = ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]
    inputs = [dep / name for name in configs]
    inputs.extend(p for p in (dep / "OAI").rglob("*") if p.is_file())
    manifest = "".join(sorted(
        (digest(p.read_bytes()) + "  " + p.relative_to(dep).as_posix() + "\n" for p in inputs),
        key=lambda line: line[66:]))
    require(digest(manifest.encode()) == LIBRARY_DIGEST,
            "Use an unmodified LF checkout of suranyi-lean at " + LIBRARY)
    print("Verified library source and build configuration", LIBRARY, len(inputs), "files", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    parser.add_argument("--prebuilt", action="store_true")
    parser.add_argument("--fresh", action="store_true")
    args = parser.parse_args()
    dep = args.library.resolve()
    code = (HERE / "Proof.lean").read_bytes()
    print("Proof.lean SHA256", digest(code), flush=True)
    proof = code.decode()
    verify_target(proof)
    verify_library(dep)
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = (dep / "lean-toolchain").read_text().strip()
    env.setdefault("LEAN_NUM_THREADS", "2")
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    subprocess.run(["lean", "--version"], cwd=dep, env=env, check=True)
    if not args.prebuilt:
        modules = re.findall(r"^import (OAI\.[\w.]+)$", proof, re.M)
        subprocess.run(["lake", "build", *modules], cwd=dep, env=env, check=True)
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                    cwd=dep, env=env, text=True).strip()
    with tempfile.TemporaryDirectory(prefix="sun-485037-") as work:
        env["LEAN_PATH"] = os.pathsep.join([work] + [
            str((dep / p).resolve()) for p in paths.split(os.pathsep) if p])
        (Path(work) / "Proof.lean").write_bytes(code)
        print("Compiling from source in an empty build directory", flush=True)
        result = subprocess.run(["lean", "-o", "Proof.olean", "Proof.lean"],
                                cwd=work, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        axioms = re.findall("'" + re.escape(THEOREM) + r"' depends on axioms: \[([^\]]*)\]",
                            result.stdout)
        require(len(axioms) == 1 and set(axioms[0].split(", ")) == ALLOWED,
                "Unexpected axiom report.")
        subprocess.run(["leanchecker", "--verbose", "Proof"], cwd=work, env=env, check=True)
        print("All new declarations passed kernel replay", flush=True)
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=work,
                                         env=env, text=True).strip()
        paranoid = Path(prefix) / "bin" / "leanchecker-paranoid"
        if paranoid.is_file():
            subprocess.run([str(paranoid), "--verbose", "Proof"], cwd=work, env=env, check=True)
            print("Additional replay with leanchecker-paranoid passed", flush=True)
        if args.fresh:
            subprocess.run(["leanchecker", "--fresh", "--verbose", "Proof"],
                           cwd=work, env=env, check=True)
            print("Fresh replay with imported declarations passed", flush=True)


if __name__ == "__main__":
    main()
