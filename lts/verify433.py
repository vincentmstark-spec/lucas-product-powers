"""Reproduce the Lucas product proof on Lean 4.33.1.

A normal run starts with an empty work directory. It reads the three pinned
source inputs, applies the compatibility diff to the 803 library modules,
builds them in dependency order, and audits the submitted statements.
Only use --reuse-library with your own trusted local build.
"""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

HERE = Path(__file__).resolve().parent
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
ML = "0df444a360eaa60ab8c11dca51a86af692955474"
DIST = "4bed305bd6c6483ccb9302893305b21e50e759c0"
STATEMENT = "622753f53ed779d1b9e4431a788186214ab89e1f947ee4e34d3887e2a300364c"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
RED = "OMA.R_mo_485037_R2"
MOD = "OMAReductions.R_mo_485037_R2"
ALLOWED_SOURCE = re.compile(r"OAI(?:\.[A-Za-z0-9_]+)+")
TOOLCHAIN = "leanprover/lean4:v4.33.1"


def check(value, message):
    if not value:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def log(*args):
    print(*args, flush=True)


def check_pin(path, pin):
    found = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
    check(found == pin, f"{path.name} is at {found}, expected {pin}")


def source_name(module):
    return Path(*module.split(".")).with_suffix(".lean")


def verify_combination():
    """Check that the full proof actually links the submitted reduction and steps."""
    read = lambda name: (HERE / (name + ".lean")).read_text(encoding="utf-8")
    reduction, h1, h2, proof = map(read, ["Reduction", "H1", "H2", "Combined"])
    extra = "import LucasSpectralLibrary\n"
    required = "import OMAStatements.S_mo_485037\n"
    h1body = h1.split(extra, 1)[1].strip()
    h2body = h2.split("import " + MOD + "\n", 1)[1].strip()
    normalize = lambda s: re.sub(r"\n{3,}", "\n\n", s.strip())
    entries = [reduction.replace(required, required + extra),
               h1body.replace("theorem OMA.solution :", "theorem Stark.prime_divisor :"),
               h2body.replace("theorem OMA.solution :", "theorem Stark.bounded_cases :")]
    for entry in entries:
        check(normalize(entry) in normalize(proof), "Combined proof differs from a component")
    target = "theorem OMA.solution : type_of% @OMA.S_mo_485037.main :="
    check(proof.count(target) == 1, "Unexpected target")
    for s in (proof, h1, h2, reduction):
        check(not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by)\b", s),
              "Unexpected proof keyword")
    log("All three components match their occurrences in Combined.lean")


def prepare(args, scratch):
    with (HERE / "dependencies.tsv").open(encoding="utf-8", newline="") as f:
        records = list(csv.DictReader(f, delimiter="\t"))
    modules = [r["module"] for r in records]
    check(len(set(modules)) == len(modules) == 803, "Unexpected dependency list")
    for r in records:
        m = r["module"]
        check(ALLOWED_SOURCE.fullmatch(m), "Unexpected module name")
        rel = source_name(m)
        src, dst = args.library / rel, scratch / rel
        check(digest(src) == r["originalSHA256"], f"Wrong source for {m}, check pin {DIST}")
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
    subprocess.run(["git", "apply", "--whitespace=nowarn", str(HERE / "mathlib-433.patch")],
                   cwd=scratch, check=True, env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(scratch.parent)))
    dependencies = {}
    for r in records:
        m = r["module"]
        dst = scratch / source_name(m)
        check(digest(dst) == r["portedSHA256"], "Port mismatch in " + m)
        src = dst.read_text(encoding="utf-8")
        req = set(re.findall(r"(?m)^(?:public |private |meta |all )*import (?:all )?(OAI\.\S+)", src))
        check(req <= dependencies.keys(), "Missing dependency for " + m)
        dependencies[m] = req
    log("Verified 803 module hashes before and after applying the source diff")
    return dependencies


def build_graph(dep, jobs, cwd, env):
    start = time.monotonic()
    def build(name):
        f = source_name(name)
        out = f.with_suffix(".olean")
        result = subprocess.run(["lean", "-DautoImplicit=false", "-j2", "-o", str(out), str(f)],
                                cwd=cwd, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            log(result.stdout)
            result.check_returncode()
        return name
    active, done, rest = set(), set(), dict(dep)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while rest or active:
            for m in list(rest):
                if len(active) == jobs:
                    break
                if rest[m] <= done:
                    active.add(pool.submit(build, m))
                    del rest[m]
            check(active, "Dependency cycle")
            results, active = wait(active, return_when=FIRST_COMPLETED)
            for item in results:
                done.add(item.result())
                if len(done) % 50 == 0 or len(done) == len(dep):
                    log(f"Built {len(done)}/{len(dep)} modules in {time.monotonic()-start:.1f} s")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("library", type=Path, help="source tree of suranyi-lean")
    p.add_argument("fc", type=Path, help="pinned formal-conjectures checkout with Mathlib cache")
    p.add_argument("statement", type=Path, help="the original statements/mo-485037.lean")
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--reuse-library", type=Path, help="root containing a built OAI/ tree")
    p.add_argument("--work", type=Path, help="a new directory to keep the build and logs")
    p.add_argument("--components", action="store_true", help="also build both steps separately")
    p.add_argument("--fresh", action="store_true", help="additional kernel replay including imports")
    args = p.parse_args()
    check(args.jobs >= 1, "Use at least one job")
    verify_combination()
    fc = args.fc.resolve()
    check_pin(fc, FC)
    check_pin(fc / ".lake/packages/mathlib", ML)
    check(digest(args.statement) == STATEMENT, "Unexpected statement")
    check((fc / "lean-toolchain").read_text().strip() == TOOLCHAIN, "Unexpected toolchain")
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = TOOLCHAIN
    env["LEAN_NUM_THREADS"] = "2"
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    version = subprocess.check_output(["lean", "--version"], env=env, cwd=fc, text=True).strip()
    check(version.startswith("Lean (version 4.33.1,"), version)
    log(version)
    log("Formal Conjectures", FC, "Mathlib", ML)
    log("Pinned statement SHA-256", STATEMENT)
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=fc,
                                    env=env, text=True).strip()
    if args.work:
        scratch = args.work.resolve()
        scratch.mkdir(parents=True, exist_ok=False)
    else:
        tmp = tempfile.TemporaryDirectory(prefix="lucas-433-")
        scratch = Path(tmp.name)
    deps = prepare(args, scratch)
    path = [str(scratch)]
    if args.reuse_library:
        root = args.reuse_library.resolve()
        for m in deps:
            check((root / source_name(m).with_suffix(".olean")).is_file(), f"Missing {m}")
        path.insert(0, str(root))
        log("Using prebuilt OAI objects supplied by the caller")
    else:
        log("Building OAI from the verified sources")
    env["LEAN_PATH"] = os.pathsep.join(path + [str((fc / s).resolve()) for s in paths.split(os.pathsep) if s])
    if not args.reuse_library:
        build_graph(deps, args.jobs, scratch, env)

    def compile_module(module, src, targets=(), placeholder=False):
        f = source_name(module)
        full = scratch / f
        full.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, full)
        log("Compile", module, digest(full))
        def run(cmd):
            r = subprocess.run(cmd, cwd=scratch, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True)
            if r.returncode:
                log(r.stdout)
                r.check_returncode()
            return r.stdout
        start = time.monotonic()
        out = run(["lean", "-j2", "-DautoImplicit=false", "-o", str(f.with_suffix(".olean")), str(f)])
        (scratch / (module + ".log")).write_text(out, encoding="utf-8")
        if not placeholder:
            check("declaration uses " not in out or "sorry" not in out, "Unproved declaration")
        else:
            log("The unmodified upstream statement contains its expected placeholder")
        log(f"Compiled in {time.monotonic()-start:.2f} s")
        if targets:
            audit = scratch / "AuditReport.lean"
            audit.write_text("import " + module + "\n" +
                             "".join(f"#print axioms {t}\n" for t in targets), encoding="utf-8")
            result = run(["lean", "-j2", audit.name])
            log(result.strip())
            for t in targets:
                matches = re.findall("'" + re.escape(t) + r"' depends on axioms: \[([^\]]*)\]", result)
                check(len(matches) == 1 and set(matches[0].split(", ")) <= STANDARD, "Axiom audit failed for " + t)
            log("Kernel replay", module)
            subprocess.run(["leanchecker", "--verbose", module], cwd=scratch, env=env, check=True)
    compile_module("OMAStatements.S_mo_485037", args.statement, placeholder=True)
    compile_module("LucasSpectralLibrary", HERE / "LucasSpectralLibrary.lean")
    compile_module("Combined", HERE/"Combined.lean",
                   ["Stark.prime_divisor", "Stark.bounded_cases", "OMA.solution",
                    "SunPairs.lucas_indices", "SunPairs.fib_indices"])
    if args.components:
        compile_module(MOD, HERE/"Reduction.lean", [RED + ".main"])
        compile_module("H1", HERE/"H1.lean", ["OMA.solution"])
        compile_module("H2", HERE/"H2.lean", ["OMA.solution"])
    if args.fresh:
        subprocess.run(["leanchecker", "--fresh", "--verbose", "Combined"],
                       cwd=scratch, env=env, check=True)
    log("Verified the exact value sets and index pairs on Lean 4.33.1")


if __name__ == "__main__":
    main()
