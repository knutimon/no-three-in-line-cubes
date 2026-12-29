# Reproducing the Lean proof

[Research note and AI disclosure](../README.md) · [Written proof](../PROOF.md) · [Theorem for M = 36](Bound36.lean) · [Theorem for M = 20](Bound20.lean) · [Build excerpt](build-excerpt.txt) · [Kernel replay](replay.txt)

## Statements

From [Bound36.lean](Bound36.lean), in the namespace `Cube`, the unconditional statement is

```lean
theorem bound36 :
    (113035 : ℝ)/104544 ≤
      liminf (fun n : ℕ => (maxPoints n : ℝ)/(n : ℝ)^2) atTop
```

The definition of `Good` is the original one in [00sodj's CubeDensity](https://github.com/00sodj/no-three-in-line-3d-lean/blob/f182762ef1ba942775bd124080d81f0613e5e878/CubeDensity/CubeDensity.lean#L1157-L1161). It requires each coordinate to be a natural number below the side length. It excludes real collinearity for every triple of distinct members. The original [maximum, characterization and attainment results](https://github.com/00sodj/no-three-in-line-3d-lean/blob/f182762ef1ba942775bd124080d81f0613e5e878/CubeDensity/CubeDensity.lean#L2398-L2417) identify the maximum over exactly those sets.

`Cube.eventual36` supplies the corresponding set for every sufficiently large side, with an arbitrary positive error subtracted from the constant. The smaller table also gives the direct existence statement `Cube.eventual108` with constant 27/25.

## Build

Use Python 3.9 or later, Git and the Lean toolchain manager elan, or Lean 4.36.0 with Lake. Mathlib is pinned to [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Allow several gigabytes for the toolchain and dependencies.

From this directory run

```sh
python3 prepare.py
```

The [preparer](prepare.py) downloads only `CubeDensity.lean`, `lean-toolchain` and `lake-manifest.json` from [revision f182762](https://github.com/00sodj/no-three-in-line-3d-lean/tree/f182762ef1ba942775bd124080d81f0613e5e878/CubeDensity). It verifies the [pinned hashes](upstream.sha256) and assembles the project in a fresh `build` directory. It executes no downloaded code. Use `--upstream /path/to/CubeDensity` for a local copy of the three files, or `--out path` to select another fresh directory.

After reviewing the assembled files, run

```sh
cd build
export LEAN_NUM_THREADS=1
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake exe cache get $(cat ../imports.txt)
lake build Bound20
lake build Bound36
lake env lean --run Replay.lean
```

The cache command obtains prebuilt Mathlib dependencies. The [Lake configuration](lakefile.toml) also supports `lake build` for both targets. On a memory-constrained machine, build `TileCheck`, `TileBridge`, `Table20`, `TileLine`, `TileMove` and `TileLimit` one at a time before `Bound20`. The larger table has separate kernel proofs for nine directions to limit peak memory.

The release test assembled a fresh project with the pinned upstream files and reused the local cache of dependencies. The project modules were built from source. [Replay.lean](Replay.lean) starts with the external imports of CubeDensity, reloads CubeDensity and the 21 extension modules in order, rejects project axioms and checks that the six specified theorems are present. This is a second pass with the same Lean kernel. The [build excerpt](build-excerpt.txt) includes the definitions, theorems and their reported axioms. The main results depend only on `propext`, `Classical.choice` and `Quot.sound`. The proof uses no `sorry`, `admit` or `native_decide`.

## How the files fit together

| Files | Role |
|---|---|
| [TileBase](TileBase.lean), [TileBits](TileBits.lean), [TileCount](TileCount.lean) | Encode open cells, their ranks, and the count of chosen cells. |
| [TileOffsets](TileOffsets.lean), [TileShapes](TileShapes.lean) | Prove geometric coverage for six reflections and six source ranks. |
| [TileCheck](TileCheck.lean), [TileSafe](TileSafe.lean) | Turn the executable check into exclusion of every possible target, including all integer shifts. |
| [Data20](Data20.lean), [Check20](Check20.lean), [Table20](Table20.lean), [Data36](Data36.lean), [Table36](Table36.lean) | Store the tables, prove their sizes and check them with kernel reduction. Check20 also rejects a deliberately wrong centre. |
| [TileLine](TileLine.lean), [TileBridge](TileBridge.lean), [TileMove](TileMove.lean) | Reduce any forbidden triple to a checked pair, rule it out and translate into the natural-number cube. |
| [TileVolume](TileVolume.lean), [TileSum](TileSum.lean), [TileLimit](TileLimit.lean) | Count the disjoint cells and pass to all sufficiently large sides. |
| [TileTheorem](TileTheorem.lean) | Derive the bound $N/(6ML^2)$ for every admissible table. |
| [Bound20](Bound20.lean), [Bound36](Bound36.lean) | Instantiate the general theorem and report axioms. |

This distribution contains the extensions and instructions to obtain the original project separately. The repository's license covers its own contributions. Third-party sources retain their original terms.
