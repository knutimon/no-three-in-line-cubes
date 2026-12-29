"""Assemble a clean Lake project from checked sources. Does not execute any of them."""
import argparse
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
REV = "f182762ef1ba942775bd124080d81f0613e5e878"
BASE = f"https://raw.githubusercontent.com/00sodj/no-three-in-line-3d-lean/{REV}/CubeDensity/"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="local CubeDensity directory at the pinned revision")
    parser.add_argument("--out", type=Path, default=HERE / "build", help="a directory that does not exist yet")
    args = parser.parse_args()
    if args.out.exists():
        parser.error("Choose a fresh output directory.")
    files = {}
    for line in (HERE / "upstream.sha256").read_text().splitlines():
        digest, name = line.split()
        if name not in {"CubeDensity.lean", "lean-toolchain", "lake-manifest.json"}:
            raise SystemExit(f"Unexpected upstream file {name}")
        if args.upstream is None:
            with urlopen(BASE + name, timeout=60) as response:
                data = response.read()
        else:
            data = (args.upstream / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch for {name}")
        files[name] = data
    if len(files) != 3:
        raise SystemExit("Incomplete upstream file list")
    for path in sorted(HERE.glob("*.lean")) + [HERE / "lakefile.toml"]:
        if path.name in files:
            raise SystemExit(f"Unexpected duplicate file {path.name}")
        files[path.name] = path.read_bytes()
    args.out.mkdir(parents=True)
    for name, data in files.items():
        (args.out / name).write_bytes(data)
    print(f"Verified three upstream files and assembled {len(files)} files in {args.out}.")


if __name__ == "__main__":
    main()
