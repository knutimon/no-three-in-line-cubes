# No three in line in integer cubes

## A lower bound for all sufficiently large cubes

[**Shifted cells**](asymptotic/cells/README.md) · [Proof](asymptotic/cells/PROOF.md) · [PDF, 5 pages](asymptotic/cells/shifted-cells.pdf) · [Lean verification](asymptotic/cells/lean/README.md) · [Release](https://github.com/knutimon/no-three-in-line-cubes/releases/tag/cells-v1.0.0)

**This research note was produced primarily by AI (OpenAI Codex and Anthropic Claude) under the direction of Knut-Martin Rasmussen. It has not been peer reviewed.** [Full contributions and AI disclosure](asymptotic/cells/README.md#contributions-and-ai-disclosure)

Let $a(n)$ be the largest number of points in an $n \times n \times n$ integer cube with no three on a straight line. The [Lean theorem](asymptotic/cells/lean/Bound36.lean) proves

$$
\liminf_{n\to\infty}\frac{a(n)}{n^2}\ge\frac{113035}{104544}=1.0812193908\ldots
$$

For every sufficiently large $n$ there is therefore a set of at least $1.081219 n^2$ points. The proof combines [Umit Kaan Usta's finite-field surface](https://github.com/umitkaanusta/no-three-in-cube/blob/b4c494acd79c509dd2a609fa3306aeddcf0b7a1f/learnings/latin/main.tex#L35-L51) and [00sodj's CubeDensity construction for 103/96](https://github.com/00sodj/no-three-in-line-3d-lean/tree/f182762ef1ba942775bd124080d81f0613e5e878/CubeDensity) with a shifted grid and two [finite cell tables](asymptotic/cells/checks/README.md).

The [earlier note proving 23983/22308](asymptotic/README.md) and its [Lean proof](asymptotic/lean/README.md) remain available.

## Finite point sets for sides 14 to 24

The research notes above are separate from the v1.2.0 dataset below.

**[Read the illustrated data note (PDF, 6 pages)](No-three-in-line-cubes-v1.2.0.pdf)** · [Download coordinates and code (ZIP)](https://github.com/knutimon/no-three-in-line-cubes/releases/download/v1.2.0/no-three-in-line-cubes-v1.2.0.zip)

The PDF and the ZIP file are from 22 December 2026. [Corrections](corrections/README.md) made after that have their own page.

Pick points from an n × n × n grid so that no three of them lie on one straight line. The line can go in any direction, and the three points don't have to be evenly spaced. How many points can you get? The exact answer is known only up to n = 6 ([OEIS A399138](https://oeis.org/A399138)). For larger cubes people publish the largest sets they have found.

This dataset gives eleven lower bounds for n = 14 to 24. Version 1.2.0 replaces the 608 points for n = 24 with a new set of **616 points**. The ten other sets are unchanged. An AI model, Claude, found the sets with some help from another one, Codex, and wrote most of this page. The exact maxima remain open in this work.

| n | Baseline | Surface method | Symmetry search | File |
| --: | --: | --: | --: | :-- |
| 14 | 242 | 223 | **248** | [n14.txt](sets/n14.txt) |
| 15 | 266 | 268 | **284** | [n15.txt](sets/n15.txt) |
| 16 | 296 | 289 | **312** | [n16.txt](sets/n16.txt) |
| 17 | 314 | 338 | **344** | [n17.txt](sets/n17.txt) |
| 18 | 344 | 360 | **380** | [n18.txt](sets/n18.txt) |
| 19 | 361 | 386 | **416** | [n19.txt](sets/n19.txt) |
| 20 | 372 | 438 | **456** | [n20.txt](sets/n20.txt) |
| 21 | 424 | **504** | 488 | [n21.txt](sets/n21.txt) |
| 22 | 484 | **532** | 524 | [n22.txt](sets/n22.txt) |
| 23 | 529 | 537 | **568** | [n23.txt](sets/n23.txt) |
| 24 | 529 | **616** | 596 | [n24.txt](sets/n24.txt) |

The number in bold is the size of the set in the file. The baselines for 14 to 18 come from [Ryan Shankar's notes](https://github.com/RyGuy108/conjecture-lab/blob/f18340adfe70e62557817374d22ab95789f7abdd/problems/cube_no_three_in_line/RESULT.md), dated 21 December 2026. For 19 to 24 we computed comparison values from [Kudriashov’s construction, Proposition 3.1](https://arxiv.org/abs/2609.25133). It gives p² points when the side p is prime. That is 361 for 19 and 529 for 23. The set for 23 also fits in the cube with side 24, and cut down to n = 20, 21 and 22 it still has 372, 424 and 484 points.

These baselines are reference values. We make no claim of priority. The formula can be adjusted to cubes that are a little smaller or larger than the prime, and for most of these sizes it then gives a good deal more. The program [quadric.cpp](quadric.cpp) tries thousands of variants, removes points that are in the way and adds new ones where there is room. Except for 22 and 24, the Surface method column shows the best results from that. Longer runs may give a few points more.

The sets with 532 and 616 points were made separately, from one variant each. For 532, seven points were added and one was taken out. The one with 616 uses a smaller prime, 19, so the points sit closer together. It starts with 680 points, but 118 lines have three or four of them. After 68 points were taken out there was room for four new ones. For n = 21, 22 and 24 the formula beat the search, so those three sets come from it. [formula.md](formula.md) explains how it works and lists the commands for the numbers that are not in bold.

## What the results establish

The sets are valid, but they are probably not the largest possible. Few people seem to have searched cubes this big. The runs behind Shankar's numbers took from half a minute to four minutes, and the notes say that the numbers for 14 to 18 are "surely far from optimal". The ones here may well be beaten soon too. For side 24, symmetry search gave 596, a surface modulo 23 gave 608, and a different surface modulo 19 gave 616 after the changes described above. For 15 and 23 the best result came up in only one run, so there is probably more to find there. For 21, 22 and 24 the surface method gave larger sets than our symmetry search.

No set can have more than 2n² points, because each of the n² columns of the grid has room for two at most. For n = 14 that gives 392, so the true answer is somewhere from 248 to 392.

For n = 8 to 13 Claude used comparison sets with 94, 117, 138, 164, 194 and 222 points, all from other people's projects. The same search program matched all of them except n = 9, where it stopped at 116. For n = 8 it had to do without the symmetry described below. The commands are at the end of [formula.md](formula.md).

## Check them

    python3 verify.py sets/*.txt
    node verify.js sets/*.txt

The first program tries every group of three points and takes about a minute. The second one looks at directions instead, shares no code with the first and is done in a second or two. You need Python 3 or Node, nothing else. The commands are for macOS and Linux. [verified.txt](verified.txt) shows what they print.

## How the search works

For these cubes the symmetry search only looks at symmetric sets, apart from the clean-up at the end. The points then come in groups, where each point is a rotation or mirror image of the others, so there are a few hundred groups to choose from instead of thousands of single points. For n = 14 to 17 Claude used the 12 symmetries you get by swapping the axes and reflecting in the centre, the same ones Shankar used. For n = 18 and up the 24 symmetries of a regular tetrahedron worked better.

The program starts with nothing and turns groups on and off at random. Three points on a line are allowed along the way, but each case counts against the set, and the program gets stricter and stricter until the set settles. This is called simulated annealing. At the end it removes what is still wrong and adds any free points.

The method is not new. [Umit Kaan Usta's project](https://github.com/umitkaanusta/no-three-in-cube) used a symmetry and simulated annealing for n = 9, and there too Claude ran the search. [Shankar's log from 21 December](https://github.com/RyGuy108/conjecture-lab/blob/f18340adfe70e62557817374d22ab95789f7abdd/problems/cube_no_three_in_line/sessions/2026-12-21-sym-tabu-12-18.md) mentions annealing over groups of symmetric points as something to try for the larger cubes.

The third line of each file in `sets` is the command that makes it again. You need a C++ compiler for that, except for n = 22 and 24, which only need Python. The last two lines here make the sets for n = 14 and n = 21 in a few seconds.

    c++ -O3 -std=c++17 search.cpp -o search
    c++ -O3 -std=c++17 quadric.cpp -o quadric
    ./search 14 diag 1000 1 1001 out14.txt
    ./quadric 21 23 1 100842 out21.txt

The others take up to a minute, except n = 23, which takes a few minutes. The programs print nothing until they are done. On another computer the search may end up with a different set, because small rounding differences can send it another way.

## Who made this

I teach guitar in Bergen, Norway, and I am not a mathematician. In December 2026 I gave Claude, which is made by Anthropic, a list of unsolved problems and asked which of them it could solve. It could not solve any of them. One was this puzzle for a 7 × 7 × 7 cube, and that led it to look at larger cubes, where fewer people had searched.

Claude wrote the search programs and both check programs, ran the searches and looked up what others had published. Claude found the 616-point set for side 24 and wrote [make24.py](make24.py). The kind of surface it uses, xy + yz + zx ≡ k modulo a prime with −k not a square, is from [Umit Kaan Usta's notes](https://github.com/umitkaanusta/no-three-in-cube/blob/1286649c8b69759567b7e69e3b6067cab9c7e2f4/a7/research/MULTIPLICATIVE.md#5-how-many-entries-must-be-missing-if-lines-wrap) of 22 December 2026. Claude read about it in those notes that day and then tried it with a smaller prime in a larger cube. Codex, from OpenAI, checked the work, found four of the extra points for n = 22, wrote [bounds.md](bounds.md) and the two small programs for n = 22, prepared the illustrated data note and put the first version of this page together.

I can't judge the mathematics myself. That is why the check programs are here. An AI wrote them too, but they are short, and you can write your own from the rule at the top. They check the sets, not the proofs in [formula.md](formula.md) and [bounds.md](bounds.md).

You can use everything on this page freely under the [MIT license](LICENSE).

Knut-Martin Rasmussen, 22 December 2026. Corrected 23 December 2026.
