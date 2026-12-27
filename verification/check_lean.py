"""Rebuild every local Lean module in a fresh directory and check the axiom report.

With Lean on PATH and mathlib already built, run from lean/:
    lake env python ../verification/check_lean.py
Only dependencies are taken from the environment. No compiled ProjectB file is reused.
"""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1] / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run():
    if not __debug__:
        raise RuntimeError("The proof checker needs Python assertions.")
    modules = {f.stem: f.read_text(encoding="utf-8")
               for f in sorted((ROOT / "ProjectB").glob("*.lean"))}
    main = (ROOT / "ProjectB.lean").read_text(encoding="utf-8")
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    imports = r"^import ProjectB\.(\w+)$"
    assert set(re.findall(imports, main, re.MULTILINE)) == set(modules)
    declared = []
    for src in modules.values():
        prefix = re.search(r"^namespace (\S+)$", src, re.MULTILINE)[1]
        declared.extend(prefix + "." + name for name in
                        re.findall(r"^(?:theorem|lemma) (\w+)", src, re.MULTILINE))
    assert declared == re.findall(r"^#print axioms (\S+)$", audit, re.MULTILINE)
    for src in [main, audit, *modules.values()]:
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", src)
    print(subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip(), flush=True)
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    paths = [p for p in paths if not (Path(p)/"ProjectB").exists()
             and not (Path(p)/"ProjectB.olean").exists()]
    with TemporaryDirectory(prefix="projectb-lean-") as directory:
        root = Path(directory)
        (root/"ProjectB").mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([directory, *paths]))
        cmd = ["lean", "-j2", "-DwarningAsError=true"]
        def build(name):
            print("Building", name, flush=True)
            subprocess.run([*cmd, "-o", str(root / (name + ".olean")), name + ".lean"],
                           env=env, cwd=ROOT, check=True)
        done = set()
        while len(done) < len(modules):
            ready = [name for name, src in modules.items() if name not in done
                     and set(re.findall(imports, src, re.MULTILINE)) <= done]
            if not ready:
                raise RuntimeError("Missing dependency or dependency cycle")
            for name in ready:
                build("ProjectB/" + name)
                done.add(name)
        build("ProjectB")
        report = subprocess.check_output([*cmd, "Audit.lean"], cwd=ROOT, env=env,
                                         encoding="utf-8")
        print(report.rstrip())
        seen = re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)", report)
        assert sorted(declared) == sorted(seen), "missing audit result"
        axioms = {a.strip() for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", report)
                  for a in group.split(",")}
        assert axioms <= ALLOWED, axioms - ALLOWED
        print(f"Passed: {len(modules)} modules, {len(seen)} declarations. Axioms: {sorted(axioms)}")


if __name__ == "__main__":
    run()
