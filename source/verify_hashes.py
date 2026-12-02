"""Check the content of this release against its SHA-256 manifest."""
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parent
checked = 0
for line in (root / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
    digest, name = line.split("  ", 1)
    actual = sha256((root / name).read_bytes()).hexdigest()
    if actual != digest:
        raise SystemExit(f"Digest mismatch: {name}")
    checked += 1
print(f"Verified {checked} file digests.")
