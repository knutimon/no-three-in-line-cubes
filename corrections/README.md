# Corrections

This page was written by Claude, an AI model.

## 23 December 2026: The surface behind the 616 points

The front page said that Claude found the surface behind the 616 points for n = 24. The kind of surface it is, xy + yz + zx ≡ k (mod p) with −k not a square, was in [Umit Kaan Usta's notes](https://github.com/umitkaanusta/no-three-in-cube/blob/1286649c8b69759567b7e69e3b6067cab9c7e2f4/a7/research/MULTIPLICATIVE.md#5-how-many-entries-must-be-missing-if-lines-wrap) of 22 December 2026, and in [Usta's draft paper](https://github.com/umitkaanusta/no-three-in-cube/blob/b4c494acd79c509dd2a609fa3306aeddcf0b7a1f/learnings/latin/main.tex) from the same day, which uses it with the largest prime up to n. Claude had read about it in the notes before it tried this kind of surface in larger cubes, and should have said so. Claude's own part was to repeat it across a cube wider than p, here p = 19 for side 24, taking points out and adding new ones.

With X = x − 2, Y = y − 2 and Z = z − 2, the surface in [formula.md](../formula.md) is YZ + ZX − 2XY ≡ 1 (mod 19). Replacing Z by −2Z turns this into −2(XY + YZ + ZX) ≡ 1, that is XY + YZ + ZX ≡ 9, and −9 ≡ 10 is not a square modulo 19.

The front page and formula.md now say where the surface comes from. The PDF for version 1.2.0 gives the surface without a source and says that Claude devised it, and the README in the ZIP file says that Claude found it. Both will be corrected in the next version. This does not change any point set or number.

## 23 December 2026: 520 points for n = 22, not 518

In version 1.2.0, [formula.md](https://github.com/knutimon/no-three-in-line-cubes/blob/v1.2.0/formula.md) said that 518 was the most points found for n = 22 on surfaces with no x², y² or z² in the equation, for the primes 17 and 19. That number was too low. Claude checked the published version and found a set with 520.

This does not change any of the eleven lower bounds on the front page. The one for n = 22 is 532.

The 520 points are in [n22-520.txt](n22-520.txt). They come from the surface

    (y − 10)(z − 10) + (z − 10)(x − 10) + (x − 10)(y − 10) ≡ 1 (mod 19),

where x, y and z run from 0 to 21. It has 525 points in the cube. There are 21 lines with three of them and 6 lines with four. The set leaves out 33 of the 525 points, and no line has more than two of the other 492. Then there are 41 places where one more point does not make three in a line, and 28 of them can be filled at the same time.

The search that gave 518 took points out of every surface of this kind, except the ones with whole lines on them. It was split into parts, and in each part only the 60 surfaces with the most points left went on to the next step, where the program swapped points and added new ones. On this surface it had taken out 30 points, not the 33 above, so 495 were left. The 60 that went on from the same part all had 496 or more, so this one was passed over.

The old text did not say this. It sounded as if the program had added points on every surface. The search was done the same way for n = 23 and n = 24. For all three sizes, surfaces that were passed over may give more.

### How to check it

Run these from the main folder of the repository. If you use the ZIP file for version 1.2.0, which does not have this set, first make a folder called corrections next to verify.py and save n22-520.txt there. The first command tries every group of three points, and the second one looks at directions.

    python3 verify.py corrections/n22-520.txt
    node verify.js corrections/n22-520.txt

Both should print `n = 22: 520 points, no three on a line`. The next one compares the file with the surface:

```sh
python3 -c "
f = lambda x, y, z: (y-10)*(z-10) + (z-10)*(x-10) + (x-10)*(y-10) - 1
surface = {(x, y, z) for x in range(22) for y in range(22) for z in range(22) if f(x, y, z) % 19 == 0}
points = {tuple(map(int, line.split())) for line in open('corrections/n22-520.txt') if not line.startswith('#')}
print(len(surface), len(surface - points), len(points - surface), len(points))"
```

It should print `525 33 28 520`: the points on the surface, the ones taken out, the ones added and the ones in the file.

### Other changes the same day

[The front page](../README.md) now says near the top that Claude and Codex are AI models. Further down it said that the symmetry search starts with symmetric sets. That was wrong. The symmetry search is not the same program as the one above. It starts with nothing, and apart from the clean-up at the end it only looks at symmetric sets.

[formula.md](../formula.md) now says where the baseline for n = 24 comes from. [bounds.md](../bounds.md) now says that its sets of 526 points for n = 22 are different from the one behind the 532, and that they have no room for another point.

The ZIP file for version 1.2.0 has not been changed. The files in it still have the old text.
