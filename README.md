# No three in line in integer cubes of side 14 to 24

**Knut-Martin Rasmussen · 22 December 2026 · Version 1.1.0**

**[Read the illustrated data note (PDF, 5 pages)](No-three-in-line-cubes-v1.1.0.pdf)** · [Download coordinates and code (ZIP)](https://github.com/knutimon/no-three-in-line-cubes/releases/download/v1.1.0/no-three-in-line-cubes-v1.1.0.zip)

Page 2 shows how replacing one point with three raises the count from 530 to 532. Page 3 maps all 532 points across the 22 layers of the cube.

For each side n, select grid points from {0,…,n−1}³ with no three on any straight line. Lines in every direction count, including triples with unequal spacing. Each file proves a lower bound on the maximum a(n). The sets do not establish the exact maximum for any of these sizes.

| Side n | Verified size | Reference, 21 Dec | Increase | Construction |
| ---: | ---: | ---: | ---: | :--- |
| 14 | [248](sets/n14.txt) | 242 | +6 | Symmetry search |
| 15 | [284](sets/n15.txt) | 266 | +18 | Symmetry search |
| 16 | [312](sets/n16.txt) | 296 | +16 | Symmetry search |
| 17 | [344](sets/n17.txt) | 314 | +30 | Symmetry search |
| 18 | [380](sets/n18.txt) | 344 | +36 | Symmetry search |
| 19 | [416](sets/n19.txt) | — | — | Symmetry search |
| 20 | [456](sets/n20.txt) | — | — | Symmetry search |
| 21 | [504](sets/n21.txt) | — | — | Modified quadric |
| 22 | [532](sets/n22.txt) | — | — | Symmetric equation with one deletion and seven additions |
| 23 | [568](sets/n23.txt) | — | — | Symmetry search |
| 24 | [608](sets/n24.txt) | — | — | Modified quadric |

The comparisons use [the Conjecture Lab table dated 21 December 2026](https://github.com/RyGuy108/conjecture-lab/blob/f18340adfe70e62557817374d22ab95789f7abdd/problems/cube_no_three_in_line/RESULT.md#outcome). Its author describes the earlier bounds as preliminary. A dash means the cited table has no entry for that side. We make no claim of worldwide priority. For context see [OEIS A399138](https://oeis.org/A399138) and [Kudriashov’s prime-side construction](https://arxiv.org/abs/2609.25133).

## The 22-cube

Keep the triples in {0,…,21}³ satisfying

    x² + y² + z² − xy − yz − zx ≡ x + y + z + 2   (mod 23).

This gives 526 points. The four sites (18,19,19), (19,18,19), (19,19,18) and (20,20,20) can all be added. The resulting 530 points are the configuration from [version 1.0.0](https://github.com/knutimon/no-three-in-line-cubes/blob/v1.0.0/sets/n22.txt).

**Version 1.1.0 reaches 532.** Remove (7,7,7) from those 530 points. Add (0,0,7), (0,7,0) and (7,0,0). The other ten configurations are unchanged.

**Two restricted maxima.** The [exhaustive check](check22.py) establishes the following facts for these specific sets.

1. Keeping all 526 base points, the unique largest extension has 530 points.
2. Keeping at least 529 of the specified 530 points, the unique largest configuration has 532 points. Every configuration with 533 or more must therefore omit at least two points of that 530-point set.

For each pair of occupied sites, divide the difference vector by the greatest common divisor of its components. Stepping in both directions from one site visits every grid point on their line. For each empty site, record all pairs that would block its addition. With the original 530 points there is no unblocked site. A single deletion releases a site precisely when the deleted point belongs to every pair blocking it. Only (7,7,7) releases three sites, no deletion releases more, and a line check confirms that all three sites work together. This proves the second statement without assuming any symmetry. It leaves the unrestricted maximum open.

    python3 make22.py > out.txt
    python3 check22.py
    python3 verify.py sets/n22.txt

The separate [mathematical note](bounds.md) gives two constructions for cubes just below any odd prime side length. They use classical finite geometry. At prime 23 the formulas alone give 500 and 526 points for sides 21 and 22. The listed configurations improve on these counts by 4 and 6 points, respectively.

## Check all eleven results

The files in [sets](sets) have three comment lines followed by integer coordinates. The Python and JavaScript programs use different tests. Either one can check the files independently, with no external libraries. Run the commands from this directory.

    python3 verify.py sets/*.txt
    node verify.js sets/*.txt

Both programs check coordinate limits and reject duplicate points. Python tests the integer cross product of the displacement vectors for every triple. It examines 168,531,820 triples across the eleven sets. Node.js checks for repeated unoriented primitive directions from each point. Both checks passed for all eleven files. See [the recorded output](verified.txt). For an optional file integrity check on macOS run `shasum -a 256 -c SHA256SUMS`.

## Reproduce the searches

Use a C++17 compiler for the search programs. The third line in each point file records the command to generate it. Choose a different output filename for each run if you want to keep the intermediate files.

    c++ -std=c++17 -O3 search.cpp -o search
    c++ -std=c++17 -O3 quadric.cpp -o quadric
    ./search 14 diag 1000 1 1001 out.txt
    ./quadric 24 23 1 100776 out.txt

On the machine used for this snapshot we regenerated all eleven files byte for byte with the included programs.

The symmetry search uses simulated annealing on orbits of grid points, followed by repair and extension. The quadric search transforms surfaces modulo a prime, adapts them to the desired grid, repairs conflicts and adds compatible points. Reproduction of a heuristic search can depend on the compiler and floating-point arithmetic. Verification of a supplied point list uses only integer calculations in the relevant range.

## Provenance

Knut-Martin Rasmussen initiated the project. Claude (Anthropic) produced the search software, the Python and JavaScript verifiers, the point sets for sides 14–21, 23 and 24, and the symmetric equation for side 22. Claude and Codex (OpenAI) both obtained the original 530-point set for side 22. Claude found the change that gives 532. Codex verified the new configuration, wrote the exhaustive checks for the two restricted maxima, developed the accompanying general constructions from the project’s formulas and assembled this release. The verification is computational. This snapshot has not been peer reviewed.

The data, accompanying text and code are distributed under the [MIT license](LICENSE).
