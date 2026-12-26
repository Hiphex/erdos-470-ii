"""Build the Lean proof from source in an empty directory and audit its target."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
toolchain = "+leanprover/lean4:v4.33.1"
mains = ["Elementary470"]
axioms = {"propext", "Classical.choice", "Quot.sound"}
if not __debug__:
    sys.exit("Leave Python assertions enabled.")


def dependencies(names):
    found, stack = {}, set()

    def visit(name):
        if name in found or name == "Std" or name.startswith("Mathlib."):
            return
        if name in stack or not re.fullmatch("[a-zA-Z0-9_]+", name):
            raise ValueError(name)
        stack.add(name)
        content = (root / (name + ".lean")).read_bytes()
        source = content.decode()
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|opaque|extern)\b", source):
            raise ValueError("Review proof or declaration in " + name)
        for child in re.findall(r"^import (\S+)", source, re.MULTILINE):
            visit(child)
        stack.remove(name)
        found[name] = content

    for name in names:
        visit(name)
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-root", type=Path, help="Mathlib checkout or a project with Mathlib as a compiled dependency")
    parser.add_argument("--kernel", action="store_true", help="also replay all declarations with leanchecker --fresh")
    args = parser.parse_args()
    if args.mathlib_root:
        base = args.mathlib_root.resolve() / ".lake"
        paths = [base / "build/lib/lean", *sorted((base / "packages").glob("*/.lake/build/lib/lean"))]
    else:
        paths = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    files = dependencies(mains)
    assert set(files) == {f.stem for f in root.glob("*.lean")}, "Unexpected files in source directory"
    paths = [p for p in paths if p.is_dir() and not any((p / (f+".olean")).exists() for f in files)]
    if not any((p / "Mathlib").is_dir() for p in paths):
        sys.exit("Supply a compiled Mathlib checkout or set LEAN_PATH as in the README.")
    print("Building", len(files), "proof files in a fresh directory")
    with TemporaryDirectory() as td:
        dest = Path(td)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(dest), *map(str, paths)])
        env.pop("LEAN_SRC_PATH", None)

        def run(command):
            proc = subprocess.run(command, cwd=dest, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            out = proc.stdout
            if out.strip():
                print(out.rstrip(), flush=True)
            if proc.returncode or any(s in out for s in ("sorryAx", "warning:", "error:")):
                sys.exit("Review output of " + " ".join(command))
            return out

        report = [run(["lean", toolchain, "--version"])]
        for name, content in files.items():
            print(name, sha256(content).hexdigest(), flush=True)
            (dest / (name + ".lean")).write_bytes(content)
            report.append(run(["lean", toolchain, "-o", name + ".olean", name + ".lean"]))
        text = "\n".join(report)
        groups = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text))
        target = "Erdos470.Elementary.erdos_470_ii"
        assert target + " : Set.Infinite PrimitiveWeird" in text
        assert target in groups and "Erdos470.Elementary.three_prime_lower_bound" in groups
        assert "StatementCheck.exact_target" in groups
        for name, entries in groups.items():
            assert set(a.strip() for a in entries.split(",") if a.strip()) <= axioms, (name, entries)
        print("Checked", len(files), "modules and", len(groups), "axiom reports.", flush=True)
        if args.kernel:
            for entry in mains:
                print("Running leanchecker --fresh --verbose", entry, flush=True)
                run(["leanchecker", toolchain, "--fresh", "--verbose", entry])
            print("Kernel replay completed", flush=True)
        for name, content in files.items():
            assert (root / (name + ".lean")).read_bytes() == content, "Source changed in " + name


if __name__ == "__main__":
    main()
