# Numerical checks for the cube construction

[Research note and credits](../README.md) · [Lift rules](../PROOF.md) · [Counts](counts.txt) · [Triple checks](triples.txt)

These computations test finite instances. The [Lean theorem](../lean/CubeBound.lean) does not depend on the programs or their output.

From this directory run the following with a POSIX shell, Python 3.8 or later and a C++17 compiler.

```sh
sh check.sh
```

[check.sh](check.sh) compiles and runs [count.cpp](count.cpp) and compares its results with [counts.txt](counts.txt). It then uses [generate.py](generate.py) to make ten point lists, compares their lengths with the counts, and feeds each list to [triples.cpp](triples.cpp). The temporary files are removed on exit. The largest lists involve billions of tests.

## Counts

Each line of [counts.txt](counts.txt) contains the prime $p$, radius $r=\lfloor p/11\rfloor$, least positive quadratic nonresidue $K$, side $n=p+2r+1$, number of lifts under 00sodj’s rule **at this same radius**, gain from the two graphs, net gain from the boxes, total and total divided by $n^2$. For example,

| $p$ | $n$ | Earlier rule | Graph gain | Box gain | Total | Total / $n^2$ |
|---:|---:|---:|---:|---:|---:|---:|
| 59 | 70 | 5,182 | 4 | 4 | 5,190 | 1.0591836735 |
| 5,003 | 5,912 | 37,493,924 | 75,326 | 4,632 | 37,573,882 | 1.0750216642 |
| 10,007 | 11,826 | 150,042,770 | 301,002 | 19,310 | 150,363,082 | 1.0751411133 |
| 15,013 | 17,742 | 337,720,176 | 676,220 | 42,486 | 338,438,882 | 1.0751649595 |

The three large rows are counts only. The C++ counter iterates through residues without materializing the point sets. Its integer sizes are chosen for the hard-coded primes.

## Exhaustive tests

The checker reads a headerless CSV file of integer coordinates, rejects duplicate or out-of-range points and visits every triple. It checks whether all three components of the cross product vanish, using integer arithmetic. The [recorded run](triples.txt) covers sides 14, 16, 20, 22, 28, 34, 44, 50, 62 and 70, totaling 39,325,997,876 triples with zero failures. At side 70 both gains are positive. The negative control contains $(0,0,0)$, $(1,2,3)$, $(3,6,9)$ and $(0,0,1)$. The checker correctly identifies rows 1, 2 and 3, which have unequal spacing.

For a short example, run

```sh
python3 generate.py 11 points.csv
c++ -std=c++17 -O3 triples.cpp -o triples
./triples 14 points.csv
```

The generator prints $p,r,K,n$ and the number of points. The checker should report 190 points, 1,125,180 triples and zero errors.
