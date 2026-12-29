# Checking the lower bound in Lean 4

[Research note and credits](../README.md) · [Written proof](../PROOF.md) · [Main Lean file](CubeBound.lean) · [Build excerpt](build-excerpt.txt) · [Kernel replay](replay.txt)

## What the theorem says

From [CubeBound.lean](CubeBound.lean), inside `namespace Cube`,

```lean
theorem cube_bound :
    (23983 : ℝ) / 22308 ≤
      Filter.liminf (fun n : ℕ => (maxPoints n : ℝ) / (n:ℝ)^2) Filter.atTop :=
  improved_limit improved_construction
```

There are no additional hypotheses. The definitions are from 00sodj’s [CubeDensity.lean](https://github.com/00sodj/no-three-in-line-3d-lean/blob/f182762ef1ba942775bd124080d81f0613e5e878/CubeDensity/CubeDensity.lean). In the [build output](build-excerpt.txt), check the following.

* `xyz` embeds three natural numbers into real three-dimensional space. `Good n S` puts each coordinate below `n` and rules out `Collinear ℝ` for every three pairwise distinct members of `S`.
* `eligible_iff` identifies precisely those sets. `maxPoints` takes the maximum cardinality and `attained` gives a witness.
* `cube_eventual` gives a witness for every sufficiently large side, for each positive error. `above_goal` proves the strict comparison with $43/40$.
* `#print axioms Cube.cube_bound` lists `propext`, `Classical.choice` and `Quot.sound`. The proof uses no `sorry`, `native_decide` or project-specific axioms.

## Reproduce the build

Use Python 3.8 or later, Git, and Lean with Lake (for example via elan). The pinned toolchain is Lean **4.36.0**. The locked mathlib revision is [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Allow several gigabytes for toolchains and dependencies.

Run from `asymptotic/lean` in a checkout of this repository.

```sh
python3 prepare.py
```

[prepare.py](prepare.py) downloads five files from [00sodj’s CubeDensity at f182762](https://github.com/00sodj/no-three-in-line-3d-lean/tree/f182762ef1ba942775bd124080d81f0613e5e878/CubeDensity). It checks [their hashes](upstream.sha256), assembles the project and checks [all 14 output hashes](project.sha256) before writing to a fresh `build` directory. To use an existing unmodified copy, run `python3 prepare.py --upstream /path/to/CubeDensity` instead. Use `--out` to choose a different destination that does not yet exist.

The preparer does not run downloaded code. Review the assembled sources before building. Then, starting in `asymptotic/lean`, run

```sh
cd build
export LEAN_NUM_THREADS=1
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake exe cache get $(cat ../imports.txt)
lake build
sh ../replay.sh
```

The cache command retrieves compiled dependencies for the [imports](imports.txt). The default build includes both upstream modules and all nine extensions. For just the lower bound, `lake build CubeBound` suffices. If memory is tight, build individual targets in the order listed in [replay.sh](replay.sh) before running the full build.

[replay.sh](replay.sh) invokes `lake env leanchecker -v` in a separate process for each module. This checks the declarations again using the Lean kernel. A combined invocation with all ten modules exited with status 139 on the test machine. The separate invocations [completed successfully](replay.txt). `CubeUniform` was built but is outside the dependency chain of `cube_bound`.

## How the sources fit together

The original `CubeDensity.lean`, `CubeUniform.lean`, `lean-toolchain` and `lake-manifest.json` are used unchanged. The preparer extends `lakefile.toml` with the additional targets. In the four templates, `-- @source A B` takes lines A through B inclusive from the pinned `CubeDensity.lean`. For `Normal` and `Limit` the preparer applies the listed substitutions to those ranges. The resulting files match the checked project byte for byte.

| Source | Role |
|---|---|
| [Regions](Regions.lean) | Defines the exceptional graphs and the two boxes. |
| [Bonus](Bonus.lean), [Normal](Normal.lean.in) | Handle the extra lifts and the rules away from the exceptional graphs. |
| [Patch](Patch.lean.in) | Checks chains of copies and their interactions at the exceptional graphs. |
| [QuarterGain](QuarterGain.lean) | Proves that deleting one point in a box frees two copies. |
| [Combine](Combine.lean.in) | Joins the rules, proves validity and counts the lifts. |
| [Volumes](Volumes.lean) | Gives discrete lower bounds for the two gains. |
| [Limit](Limit.lean.in) | Adapts 00sodj’s passage from finite estimates to the lower limit. |
| [CubeBound](CubeBound.lean) | Proves the finite estimate, derives the final theorems and prints the axiom checks. |

This repository distributes the extensions and assembly instructions. The upstream project is obtained separately. This repository’s license grants no rights over third-party sources. See [the contribution statement](../README.md#contributions-and-ai-disclosure) for the origins of the mathematics and code.
