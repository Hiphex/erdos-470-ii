"""Check the single-file solution against the original Formal Conjectures source."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import time
import re

root = Path(__file__).resolve().parent
family = "Erdos470.erdos_470.parts.ii"
target = Path("FormalConjectures/ErdosProblems/470.lean")
pin = "579dd0c0a255040cbfc688640b953f63ded5d685bea073d229989714a2b691e0"
version = "+leanprover/lean4:v4.33.1"
audit = """import Catalogue

/-! Check both spellings of the conclusion and their dependencies. -/

#check OMA.solution
#print axioms OMA.solution
theorem audited_conclusion :
    Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird} :=
  OMA.solution
#check audited_conclusion
#print axioms audited_conclusion
"""


def check(project, dest):
    src = (project / target).read_bytes()
    if sha256(src).hexdigest() != pin:
        raise ValueError("The original 470.lean differs from the pinned version.")
    proof = (root / "proofs" / (family + ".lean")).read_bytes()
    declaration = f"theorem OMA.solution : type_of% @{family} :="
    if proof.decode().count(family) != 1 or declaration not in proof.decode():
        raise ValueError("Check the single use of the reference theorem in the type.")
    print("Problem SHA-256", pin)
    print("Solution SHA-256", sha256(proof).hexdigest())
    print("Solution size", len(proof), "bytes")
    (dest / target).parent.mkdir(parents=True)
    (dest / target).write_bytes(src)
    (dest / "Catalogue.lean").write_bytes(proof)
    (dest / "Audit.lean").write_text(audit)
    lib = project / ".lake"
    paths = [dest, lib / "build/lib/lean", *sorted((lib / "packages").glob("*/.lake/build/lib/lean"))]
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths if p.is_dir())
    env.pop("LEAN_SRC_PATH", None)

    def run(*args, reference=False):
        start = time.monotonic()
        print("Running lean", *args, flush=True)
        p = subprocess.run(["lean", version, *args], cwd=dest, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out = p.stdout
        if out.strip():
            print(out.rstrip())
        print(f"Exit {p.returncode} after {time.monotonic()-start:.2f} s", flush=True)
        if p.returncode or "error:" in out:
            raise ValueError("Failed to check " + args[-1])
        if reference:
            for line in out.splitlines():
                if line and not line.endswith("warning: declaration uses `sorry`"):
                    raise ValueError("Unexpected reference diagnostic")
        elif "warning:" in out or "sorryAx" in out:
            raise ValueError("Proof diagnostic")
        return out

    run("--version")
    print("The imported catalogue itself has seven open statements with placeholders.")
    run("-o", str(target.with_suffix(".olean")), str(target), reference=True)
    run("-j", "2", "-o", "Catalogue.olean", "Catalogue.lean")
    log = run("Audit.lean")
    for name in ("OMA.solution", "audited_conclusion"):
        literal = re.escape(name)
        found = re.search(r"'" + literal + r"' depends on axioms:\s*\[([^\]]*)\]", log)
        if not found or set(x.strip() for x in found[1].split(",")) != {
                "propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("Check assumptions for " + name)
    if "OMA.solution : Set.Infinite Erdos470.PrimitiveWeird" not in log:
        raise ValueError("Unexpected target")
    print("PASS. Both conclusions have the required type and the standard three axioms only.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        check(args.formal_conjectures.resolve(), Path(folder))
