"""Verify the complete source distribution, ignoring only its root Git metadata."""
from pathlib import Path
import hashlib
import os
import re

def verify(root):
    expected = {}
    for row in (root / "SHA256SUMS").read_text().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", row)
        if not match:
            raise ValueError("Malformed hash manifest")
        digest, name = match.groups()
        path = Path(name)
        if path.is_absolute() or ".." in path.parts or name in expected:
            raise ValueError(f"Unsafe or repeated entry: {name}")
        expected[name] = digest
    files = set()
    for directory, dirs, names in os.walk(root):
        base = Path(directory)
        if base == root:
            dirs[:] = [d for d in dirs if d != ".git"]
            names = [n for n in names if n not in (".git", "SHA256SUMS")]
        for name in [*dirs, *names]:
            if (base / name).is_symlink():
                raise ValueError(f"Unexpected symlink: {name}")
        files.update((base / name).relative_to(root).as_posix() for name in names)
    if files != set(expected):
        raise ValueError(f"File list differs: {sorted(files ^ set(expected))}")
    for name, digest in expected.items():
        with (root / name).open("rb") as source:
            check = hashlib.sha256()
            for chunk in iter(lambda: source.read(1 << 20), b""):
                check.update(chunk)
        if check.hexdigest() != digest:
            raise ValueError(f"Checksum mismatch: {name}")
    print(f"Verified all {len(files)} payload files.")

if __name__ == "__main__":
    verify(Path(__file__).resolve().parents[1])
