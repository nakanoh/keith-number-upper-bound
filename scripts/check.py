#!/usr/bin/env python3
"""Replay the checks on the sources in this directory. Uses only the Python standard library."""
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
os.environ.setdefault("LEAN_NUM_THREADS", "2")


def check(condition, reason):
    if not condition:
        raise SystemExit(reason)


def run(*args, expect=0, echo=True):
    print("$", shlex.join(args), flush=True)
    proc = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if echo or proc.returncode != expect:
        print(proc.stdout, end="", flush=True)
    print("exit", proc.returncode, flush=True)
    check(proc.returncode == expect, "unexpected exit status")
    return proc.stdout


def entries(base):
    for p in sorted(base.iterdir()):
        if base == Path(".") and p.name in (".lake", ".git"):
            continue
        check(not p.is_symlink(), f"symbolic link: {p}")
        if p.is_dir():
            yield from entries(p)
        else:
            check(p.is_file(), f"irregular path: {p}")
            yield p


def structural_checks():
    files = list(entries(Path(".")))
    for f in ["README.md", "LICENSE", "formalization.yaml", "lakefile.toml",
              "lean-toolchain", "lake-manifest.json", "Challenge.lean", "Solution.lean"]:
        check(Path(f) in files, f"missing {f}")
    check("allowNonModules" not in Path("lakefile.toml").read_text(), "module check disabled")
    conf = json.loads(Path("comparator.json").read_text())
    check(set(conf) == {"challenge_module", "solution_module", "theorem_names",
                         "permitted_axioms"}, "wrong Comparator keys")
    check((conf["challenge_module"], conf["solution_module"]) == ("Challenge", "Solution"),
          "unexpected module names")
    check(conf["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"],
          "unexpected permissions")
    names = conf["theorem_names"]
    check(len(names) == 9 and len(set(names)) == 9, "unexpected selection")
    modules = []
    banned = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by")
    for p in files:
        if p.suffix != ".lean":
            continue
        src = p.read_text()
        name = ".".join(p.with_suffix("").parts)
        modules.append(name)
        n, size = len(src.splitlines()), p.stat().st_size
        check(src.startswith("module\n") and n <= 10000, f"module or line error in {p}")
        if name == "Challenge":
            check(n <= 1000 and size <= 100 * 1024, "oversized challenge")
            check(all(x.startswith("Mathlib.") for x in
                      re.findall(r"^(?:public )?import (\S+)", src, re.M)), "non-Mathlib import")
            check(src.count("\n  sorry\n") == len(names), "unexpected challenge holes")
        else:
            for word in banned:
                check(word not in src, f"forbidden text in {p}")
            check("import Challenge" not in src, f"Challenge dependency in {p}")
        if name in ("Challenge", "Solution"):
            found = ["KeithNumber." + x for x in re.findall(r"^theorem (\w+)", src, re.M)]
            check(found == names, f"declaration mismatch in {p}")
        print(f"{p}  {n} lines  {size} bytes  OK")
    print(f"{len(modules)} modules, no symlinks, no forbidden text on the proof side")
    return conf, modules


def count_hashes():
    lines = Path("SHA256SUMS").read_text().splitlines()
    records = {}
    for ln in lines:
        digest, name = ln.split("  ", 1)
        check(name not in records, f"duplicate hash line for {name}")
        records[name] = digest
    actual = {str(p): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in entries(Path(".")) if p != Path("SHA256SUMS")}
    check(actual == records, "SHA256SUMS does not match the complete payload")
    print("All", len(actual), "payload hashes verified")


def lean_checks(conf, modules):
    run("lean", "--version")
    run("lake", "--version")
    out = run("lake", "--wfail", "build")
    check(not re.search(r"\b(warning|error):", out, re.I), "unclean build")
    for pkg in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        rev = run("git", "-C", ".lake/packages/" + pkg["name"], "rev-parse", "HEAD").strip()
        check(rev == pkg["rev"], "dependency differs from manifest")
    # Separate processes keep the memory used for loading imports bounded.
    for name in modules:
        replay = run("lake", "env", "leanchecker", "--verbose", name)
        check("replaying " + name in replay.splitlines(), f"missing replay {name}")
    print(f"Kernel replay complete for all {len(modules)} modules")
    with tempfile.TemporaryDirectory() as td:
        probe = Path(td) / "Audit.lean"
        probe.write_text("module\nimport Solution\n\n" + "".join(
            "#print axioms " + n + "\n" for n in conf["theorem_names"]))
        output = run("lake", "env", "lean", "-DwarningAsError=true", str(probe))
        reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
        check([n for n, _ in reports] == conf["theorem_names"], "incomplete audit")
        for n, dependencies in reports:
            check(set(dependencies.split(", ")) == set(conf["permitted_axioms"]),
                  f"unexpected dependency in {n}")
        print("All", len(reports), "selected proofs use exactly the three permitted axioms")
        source = Path("Solution.lean").read_text()
        mutant = Path(td) / "Mutant.lean"
        mutant.write_text(source)
        run("lake", "env", "lean", "-DwarningAsError=true", str(mutant))
        for label, before, after, expected in [
            ("decimal base 5 changed to 4", "7 * (k + 1) * 5 ^ k := by",
             "7 * (k + 1) * 4 ^ k := by", "type mismatch"),
            ("insufficient Fibonacci offset 6", "keith_count_base 10 k 7",
             "keith_count_base 10 k 6", "decide")]:
            check(source.count(before) == 1, "unexpected mutation site")
            mutant.write_text(source.replace(before, after))
            print("Negative control:", label)
            text = run("lake", "env", "lean", "-DwarningAsError=true", str(mutant), expect=1)
            check("error" in text.lower() and expected in text.lower(), "unrelated rejection")
            print("Confirmed rejection:", label)
    for script in ["verify", "crosscheck", "tamper"]:
        run("python3", "-B", "audit/keith/" + script + ".py")
    print("PASS. Run lake comparator separately for the sandboxed comparison.")


if __name__ == "__main__":
    conf, modules = structural_checks()
    if sys.argv[1:] != ["--before-packaging"]:
        count_hashes()
    if sys.argv[1:] != ["--files-only"]:
        lean_checks(conf, modules)
