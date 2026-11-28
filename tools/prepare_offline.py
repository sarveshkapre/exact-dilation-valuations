"""Prepare a new standalone Lake workspace from the bundled, pinned upstream sources."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import shutil
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new directory, outside the release")
    args = parser.parse_args()
    dest = args.destination.resolve()
    if dest.exists() or ROOT == dest or ROOT in dest.parents:
        parser.error("Choose an unused path outside the release.")
    archive = ROOT / "dependencies/sources.tar.gz"
    expected = (ROOT / "dependencies/sources.sha256").read_text().split()[0]
    if hashlib.sha256(archive.read_bytes()).hexdigest() != expected:
        raise ValueError("Upstream source SHA-256 mismatch.")
    locks = json.loads((ROOT / "dependencies/upstream-lock.json").read_text())
    allowed = {p["name"] for p in locks["packages"]}
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        work = Path(tmp) / "proof"
        vendor = work / "vendor"
        vendor.mkdir(parents=True)
        with tarfile.open(archive) as tar:
            for item in tar:
                path = PurePosixPath(item.name)
                if not item.isfile() or path.is_absolute() or ".." in path.parts or path.parts[0] not in allowed:
                    raise ValueError(f"Invalid upstream member: {path}")
                file = vendor / path
                file.parent.mkdir(parents=True, exist_ok=True)
                with file.open("xb") as output, tar.extractfile(item) as source:
                    shutil.copyfileobj(source, output)
        for file in [*ROOT.glob("*.lean"), ROOT/"lean-toolchain", ROOT/"Makefile"]:
            shutil.copyfile(file, work/file.name)
        (work/"manuscript").mkdir()
        for source in (ROOT/"manuscript").glob("*.tex"):
            shutil.copyfile(source, work/"manuscript"/source.name)
        for directory in ("certificates","verification","tools"):
            shutil.copytree(ROOT/directory,work/directory,ignore=shutil.ignore_patterns("__pycache__"))
        config = (ROOT / "lakefile.toml").read_text().splitlines()
        config = [line for line in config if not line.startswith("rev = ")]
        config = ['path = "vendor/mathlib"' if line.startswith("git = ") else line for line in config]
        (work/"lakefile.toml").write_text("\n".join(config)+"\n")
        for pkg in locks["packages"]:
            for key in ("url","subDir","rev","inputRev"):
                pkg.pop(key,None)
            pkg.update(type="path", dir="vendor/"+pkg["name"])
        (work/"lake-manifest.json").write_text(json.dumps(locks,indent=2)+"\n")
        work.rename(dest)
    print("Prepared a clean workspace with the sources of all nine pinned dependencies.")

if __name__ == "__main__":
    main()
