"""Reproduce the Lean source tree. Only read and write files. No shell commands."""
import argparse
import hashlib
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
REV = "f182762ef1ba942775bd124080d81f0613e5e878"
BASE = f"https://raw.githubusercontent.com/00sodj/no-three-in-line-3d-lean/{REV}/CubeDensity/"
MODULES = "Regions Bonus Normal QuarterGain Combine Patch Volumes Limit CubeBound".split()

# These substitutions apply only to the marked ranges of CubeDensity.lean.
# They are specific to the pinned revision and the resulting files are hashed.
RULES = {
    "Normal": [
        ("(mask r (N₁ P)).drop", "(emptyHere r (N₁ P))"),
        ("(mask r (N₂ P)).drop", "(emptyHere r (N₂ P))"),
        ("extra_shape", "bonusShape"), ("extra r", "bonusBit r"),
        ("def extra ", "def bonusBit "), ("[extra,", "[bonusBit,"),
        ("expanded", "normalBits"), ("prohibit", "blockPos"),
    ],
    "Limit": [
        ("4733/3200", "181/121"), ("343/153600", "91/15972"),
        ("227527/153600", "23983/15972"), ("103/96", "23983/22308"),
        ("(103 : ℝ) / 96", "(23983 : ℝ) / 22308"),
        ("7*p/80", "p/11"), ("7/160", "1/22"),
        ("(7:ℝ)*p", "(p:ℝ)"), ("7*p ≤ 80", "p ≤ 11"), ("≤ 7*p", "≤ p"), ("80*r", "11*r"),
        ("80*(", "11*("), ("10*r", "11*r"), ("80/3", "182/3"),
        ("80*H*s", "182*H*s"), ("+ 6*p^3", "+ 40*p^3"),
        ("+ p^3", "+ 3*p^3"), ("+ (p:ℝ)^3", "+ 3*(p:ℝ)^3"),
        ("47*p^2", "64*p^2"), ("47*(p:ℝ)^2", "64*(p:ℝ)^2"),
        ("40/47", "11/13"),
        ("(47 : ℝ) / 40", "(13 : ℝ) / 11"), ("100", "128"),
        ("theorem ", "private theorem "),
        ("base_algebra", "improved_base_algebra"),
        ("cube_algebra", "improved_cube_algebra"),
        ("combine_algebra", "improved_combine_algebra"),
        ("dense_estimate", "improved_dense_estimate"),
        ("denser_prime p", "improved_denser_prime e p"),
        ("eventual_bound (23983", "improved_eventual_bound e (23983"),
    ],
}


def expand(module, template, original):
    """A source marker specifies an inclusive, 1-based line range."""
    source = original.splitlines(keepends=True)
    parts = []
    for line in template.splitlines(keepends=True):
        if line.startswith("-- @source "):
            _, _, start, end = line.split()
            line = "".join(source[int(start) - 1:int(end)])
            for old, new in RULES.get(module, []):
                line = line.replace(old, new)
        parts.append(line)
    return "".join(parts)


def check(name, data, expected):
    if hashlib.sha256(data).hexdigest() != expected:
        raise SystemExit(f"SHA-256 mismatch for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="local copy of 00sodj's original CubeDensity directory")
    parser.add_argument("--out", type=Path, default=HERE / "build", help="destination (must not exist)")
    args = parser.parse_args()
    if args.out.exists():
        parser.error(f"{args.out} exists. Use --out with a fresh path.")
    files = {}
    for row in (HERE / "upstream.sha256").read_text().splitlines():
        digest, name = row.split()
        if args.upstream is not None:
            data = (args.upstream / name).read_bytes()
        else:
            with urlopen(BASE + name, timeout=60) as response:
                data = response.read()
        check(name, data, digest)
        files[name] = data

    original = files["CubeDensity.lean"].decode()
    for module in MODULES:
        name = module + ".lean"
        template = HERE / (name + ".in")
        if template.is_file():
            files[name] = expand(module, template.read_text(encoding="utf-8"), original).encode()
        else:
            files[name] = (HERE / name).read_bytes()
    lake = files["lakefile.toml"].decode().replace('"CubeUniform"]', '"CubeUniform", "CubeBound"]')
    for module in MODULES:
        lake += f'\n[[lean_lib]]\nname = "{module}"\n'
    files["lakefile.toml"] = lake.encode()

    hashes = (HERE / "project.sha256").read_text().splitlines()
    for row in hashes:
        digest, name = row.split()
        check(name, files[name], digest)
    if set(files) != {row.split()[1] for row in hashes}:
        raise SystemExit("Unexpected project file list")
    args.out.mkdir(parents=True)
    for name, data in files.items():
        (args.out / name).write_bytes(data)
    print(f"Verified {len(files)} files in {args.out}. Review the sources before building.")


if __name__ == "__main__":
    main()
