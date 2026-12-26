"""Rebuild both the original proof and the additional cluster theorems."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import importlib.util
import shutil

here = Path(__file__).resolve().parent
base = here.parent / "lean"

def main():
    spec = importlib.util.spec_from_file_location("proof_build", base / "verify.py")
    proof = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(proof)
    files = [*sorted(base.glob("*.lean")), *sorted(here.glob("*.lean"))]
    if len(files) != len(set(f.name for f in files)):
        raise ValueError("Overlapping modules")
    with TemporaryDirectory() as td:
        proof.root = Path(td)
        proof.mains = ["ClusterPowers"]
        for f in files:
            shutil.copyfile(f, proof.root/f.name)
        sources = proof.dependencies(proof.mains)
        if set(sources) != {f.stem for f in files}:
            raise ValueError("The supplied files must form the full dependency closure")
        key = "near_powers"
        for needle in ("#check " + key, "#print axioms " + key, "theorem " + key):
            if needle not in sources["ClusterPowers"].decode():
                raise ValueError(needle)
        proof.main()
        for f in files:
            if sha256(f.read_bytes()).digest() != sha256(sources[f.stem]).digest():
                raise ValueError("Input changed during compilation " + f.name)
        print("Verified all original and extension file hashes.")


if __name__ == "__main__":
    main()
