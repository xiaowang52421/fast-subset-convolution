"""Reproduce finite tests from this directory. Use --long for the larger packet run."""
import argparse
from pathlib import Path
import os
from platform import python_version
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy
import sympy

ROOT = Path(__file__).resolve().parent
TESTS = ("symbolic", "finite", "routing", "spectral", "flags", "endpoints",
         "tagged_power", "fourier_level", "box", "correction",
         "amplified", "color", "transfer", "local_obstruction", "rounded", "exact_buckets", "pair_check", "generalized",
         "cover", "cover_bound_checks", "linear_cover_xor", "overlap",
         "deformation", "box_check")


def verify(long: bool, compiler: str):
    if not __debug__:
        raise RuntimeError("The test suite needs Python assertions. Remove -O or PYTHONOPTIMIZE.")
    print(f"Python {python_version()}, NumPy {numpy.__version__}, SymPy {sympy.__version__}")
    print(f"Large packet lengths: {long}")
    print(subprocess.check_output([compiler, "--version"], text=True).splitlines()[0])
    with TemporaryDirectory(prefix="astra-subsets-") as directory:
        exe = Path(directory) / ("exhaustive.exe" if os.name == "nt" else "exhaustive")
        cmd = [compiler, "-std=c++23", "-O2", "-Wall", "-Wextra", "-Werror", "-pedantic"]
        if os.name == "nt":
            cmd.append("-static")
        subprocess.run([*cmd, "tests/exhaustive.cpp", "-o", str(exe)], cwd=ROOT, check=True)
        print("\n[tests/exhaustive.cpp]", flush=True)
        subprocess.run([str(exe)], cwd=ROOT, check=True)
    for name in TESTS:
        print(f"\n[tests.{name}]", flush=True)
        cmd = [sys.executable, "-B", "-u", "-X", "utf8", "-m", "tests." + name]
        if name == "correction" and long:
            cmd.append("--long")
        subprocess.run(cmd, cwd=ROOT, check=True)
    print("\nAll finite checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--long", action="store_true", help="Include lengths 53, 86, 128 and 129.")
    parser.add_argument("--cxx", default=os.environ.get("CXX", "g++"), help="C++23 compiler")
    args = parser.parse_args()
    verify(args.long, args.cxx)
