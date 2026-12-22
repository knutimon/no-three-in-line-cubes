# No three in line in integer cubes of side 14 to 24

**Knut-Martin Rasmussen · 22 December 2026 · Version 1.0.0**

For each side n, select grid points from {0,…,n−1}³ with no three on any straight line. Lines in every direction count, including triples with unequal spacing. Each file proves a lower bound on the maximum a(n). The sets do not establish the exact maximum for any of these sizes.

| Side n | Verified size | Shankar, 21 Dec | Increase | Construction |
| ---: | ---: | ---: | ---: | :--- |
| 14 | [248](sets/n14.txt) | 242 | +6 | Symmetry search |
| 15 | [284](sets/n15.txt) | 266 | +18 | Symmetry search |
| 16 | [312](sets/n16.txt) | 296 | +16 | Symmetry search |
| 17 | [344](sets/n17.txt) | 314 | +30 | Symmetry search |
| 18 | [380](sets/n18.txt) | 344 | +36 | Symmetry search |
| 19 | [416](sets/n19.txt) | — | — | Symmetry search |
| 20 | [456](sets/n20.txt) | — | — | Symmetry search |
| 21 | [504](sets/n21.txt) | — | — | Modified quadric |
| 22 | [530](sets/n22.txt) | — | — | Symmetric equation and four extra points |
| 23 | [568](sets/n23.txt) | — | — | Symmetry search |
| 24 | [608](sets/n24.txt) | — | — | Modified quadric |

The comparisons use [Ryan Shankar’s results dated 21 December 2026](https://github.com/RyGuy108/conjecture-lab/blob/f18340adfe70e62557817374d22ab95789f7abdd/problems/cube_no_three_in_line/RESULT.md#outcome). A dash means the cited table has no entry for that side. We make no claim of worldwide priority. For context see [OEIS A399138](https://oeis.org/A399138) and [Kudriashov’s prime-side construction](https://arxiv.org/abs/2609.25133).

## The 22-cube

Keep the triples in {0,…,21}³ satisfying

    x² + y² + z² − xy − yz − zx ≡ x + y + z + 2   (mod 23).

There are 526. Add (18,19,19), (19,18,19), (19,19,18) and (20,20,20). All four work together.

**Exact result for this base.** Keeping all 526 points fixed, these are the only possible additions. The program [check22.py](check22.py) inspects all 138,075 pairs of base points. For each pair it divides the difference vector by the greatest common divisor of its components, then traverses the line in both directions with that primitive step. This visits every lattice site on the line, including sites between the pair. It rules out every candidate except the four listed above and checks the enlarged set again. A larger set would have to omit at least one of the 526 base points.

    python3 make22.py > out.txt
    python3 check22.py
    python3 verify.py sets/n22.txt

The separate [mathematical note](bounds.md) gives two general constructions for cubes just below any odd prime side length.

## Check all eleven results

The files in [sets](sets) have three comment lines followed by integer coordinates. The Python and JavaScript programs use different tests. Either one can check the files independently, with no external libraries. Run the commands from this directory.

    python3 verify.py sets/*.txt
    node verify.js sets/*.txt

Both programs check coordinate limits and reject duplicate points. Python tests the integer cross product of the displacement vectors for every triple. It examines 168,250,920 triples across the eleven sets. Node.js checks for repeated unoriented primitive directions from each point. Both checks passed for all eleven files. See [the recorded output](verified.txt). For an optional file integrity check on macOS run `shasum -a 256 -c SHA256SUMS`.

## Reproduce the searches

Use a C++17 compiler for the search programs. The third line in each point file records the command to generate it. Choose a different output filename for each run if you want to keep the intermediate files.

    c++ -std=c++17 -O3 search.cpp -o search
    c++ -std=c++17 -O3 quadric.cpp -o quadric
    ./search 14 diag 1000 1 1001 out.txt
    ./quadric 24 23 1 100776 out.txt

On the machine used for this snapshot we regenerated all eleven files byte for byte with the included programs.

The symmetry search uses simulated annealing on orbits of grid points, followed by repair and extension. The quadric search transforms surfaces modulo a prime, adapts them to the desired grid, repairs conflicts and adds compatible points. Reproduction of a heuristic search can depend on the compiler and floating-point arithmetic. Verification of a supplied point list uses only integer calculations in the relevant range.

## Provenance

Knut-Martin Rasmussen initiated the project. Claude (Anthropic) produced the search software, the Python and JavaScript verifiers, the point sets for sides 14–21, 23 and 24, and the symmetric equation for side 22. Both Claude and Codex (OpenAI) obtained the same 530-point set for side 22. Codex wrote the checks specific to side 22, developed the accompanying general constructions from the project’s formulas and assembled this release. The verification is computational. This snapshot has not been peer reviewed.

The data, accompanying text and code are distributed under the [MIT license](LICENSE).
