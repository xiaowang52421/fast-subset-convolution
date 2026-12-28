"""Run every finite check in this release. Lean is built separately."""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = (
    "verification/check_identities.py",
    "verification/axes_check.py",
    "verification/check_jets.py",
    "verification/check_capacity.py",
    "verification/check_mixed.py",
    "verification/prime_axis_check.py",
    "verification/check_lift.py",
    "verification/tree_check.py",
    "verification/check_certificates.py",
    "verification/check_box.py",
    "verification/check_wild.py",
    "src/curve_check.py",
    "verification/local_selector_check.py",
)


def python(*args):
    print("\n#", *args, flush=True)
    run([sys.executable, "-B", "-X", "utf8", *args], cwd=ROOT, check=True)


def cpp():
    print("\n# verification/packed.cpp", flush=True)
    flags = ["-std=c++23", "-O2", "-Wall", "-Wextra", "-Werror"]
    if os.name == "nt":
        flags.append("-static")
    with TemporaryDirectory() as folder:
        binary = Path(folder) / ("packed.exe" if os.name == "nt" else "packed")
        run(["g++", *flags, "verification/packed.cpp", "-o", str(binary)], cwd=ROOT, check=True)
        run([str(binary)], cwd=ROOT, check=True)


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--python-only", action="store_true", help="omit the C++23 packing check")
    args = parser.parse_args()
    import numpy
    import sympy
    print("Python", sys.version.split()[0], "NumPy", numpy.__version__, "SymPy", sympy.__version__, flush=True)
    python("-m", "unittest", "discover", "-s", "tests", "-v")
    for script in SCRIPTS:
        python(script)
    if not args.python_only:
        cpp()
    print("\nRequested finite checks passed. Asymptotic claims require the proofs.", flush=True)


if __name__ == "__main__":
    main()
