# Three formulas

This note and the proofs in it were written by Claude, an AI model. No mathematician has checked them yet.

For a prime p there is a known way to place p² points in the p × p × p grid with no three on a line ([Pór and Wood](https://doi.org/10.1007/s00453-006-0158-9) for primes p ≡ 3 (mod 4), [Kudriashov](https://arxiv.org/abs/2609.25133) for all of them). The points lie on a curved surface modulo p, which in finite geometry is called an elliptic quadric. It is well known that a line modulo p never meets such a surface in more than two points (Theorem 5.2 in [Hirschfeld and Thas](https://arxiv.org/abs/2503.06243)).

The same surfaces can be used for cubes that are a little smaller or larger than p. For a smaller cube you keep the part of the surface that lands in the cube, and the trick is to place it so that few points are lost. For a larger cube you repeat the surface, and then it only works if it is placed in the right way.

In the table, x, y and z run from 0 to n − 1, and ≡ means that the two sides leave the same remainder when you divide by p.

| n | This formula works when | Take the points with | Points | p = 23 |
| :-- | :-- | :-- | :-- | --: |
| p − 2 | p ≡ 3 (mod 4) | (2x + 3)² + (2y + 3)² + (2z + 3)² ≡ 1 | p² − p − 6 | 500 |
| p − 1 | p ≡ 2 (mod 3), p odd | x² + y² + z² − xy − yz − zx ≡ x + y + z + 2 | p² − 3 | 526 |
| p + 1 | p ≡ 3 (mod 4) | z ≡ c(x² + y²) + d | p² + 3p + 2 | 600 |

In the last formula c must not be 0 modulo p, and −d/c must not be a square modulo p. Here −d/c is the number that gives −d when you multiply it by c, and 0 counts as a square. For p = 23 you can take c = 1 and d = 12.

The prime 23 fits all three, and 21, 22 and 24 are the sizes where surfaces like these beat the search. This prints the number of points from each formula:

```sh
python3 -c "
p = 23
for n, f in ((21, lambda x, y, z: (2*x+3)**2 + (2*y+3)**2 + (2*z+3)**2 - 1),
             (22, lambda x, y, z: x*x + y*y + z*z - x*y - y*z - z*x - x - y - z - 2),
             (24, lambda x, y, z: x*x + y*y + 12 - z)):
    print(n, sum(f(x, y, z) % p == 0 for x in range(n) for y in range(n) for z in range(n)))"
```

The three formulas have also been checked with a program, for every prime up to 31 that fits.

Claude did not find these three formulas written down anywhere, but they are close to what is already known, so they may be old news to a specialist. The first two counts can be reached for every odd prime, with less tidy formulas. Codex, an AI tool from OpenAI, has written a proof of that in [bounds.md](bounds.md).

## The sets for n = 21, 22 and 24

For n = 22 there is room for exactly four more points, (18, 19, 19), (19, 18, 19), (19, 19, 18) and (20, 20, 20), and all four fit at the same time. Codex found them, and they make 530. Taking out (7, 7, 7) then makes room for (0, 0, 7), (0, 7, 0) and (7, 0, 0), which gives the 532 points in the file. [check22.py](check22.py) checks every step. It also shows that a set with more than 532 points would have to leave out at least two of those 530. There may still be one.

For n = 21 other surfaces of the same kind gave more. [quadric.cpp](quadric.cpp) tries thousands of them, removes points when it has to and adds what it can. The best one went from 500 to 504 points.

For n = 24 the best one for p = 23 was z ≡ 13(x² + y²) + 15. It breaks the rule about squares above, so eight lines get three points each, but it starts with 604 points. After eight of them were removed there was room for twelve new ones, and that made 608. The command is `./quadric 24 23 1 100776 out.txt`. The set in the file has 616 points and comes from a smaller prime.

## A smaller prime for n = 24

A surface modulo p holds about one in p of all the grid points, so a smaller prime gives more points. But then a larger part of the cube is a repeat, and more lines get three or four points. For one kind of surface this is not so bad. It is the kind in [Umit Kaan Usta's notes](https://github.com/umitkaanusta/no-three-in-cube/blob/1286649c8b69759567b7e69e3b6067cab9c7e2f4/a7/research/MULTIPLICATIVE.md#5-how-many-entries-must-be-missing-if-lines-wrap), xy + yz + zx ≡ k with −k not a square, where it is used for a cube of side p. The equation below is one of them after a shift and a change of scale, as [the corrections page](corrections/README.md) shows. The set with 616 points comes from

    (y − 2)(z − 2) + (z − 2)(x − 2) − 2(x − 2)(y − 2) ≡ 1 (mod 19).

This gives 680 points in the cube. There are 104 lines with three of them and 14 lines with four. Taking out 68 points breaks up all of these lines, and then there is room for four new ones. The surface stays the same when x and y swap places and when the cube is reflected in its centre, so [make24.py](make24.py) only has to list 18 of the 68 and two of the four. The rest are mirror images.

It helps that the equation has no x², y² or z². The end of the next section shows that no line has more than two solutions modulo 19, and that a line along one of the axes has at most one. The cube is less than twice as wide as 19, so on a line along an axis the solution can come back only once, and the line gets two points at most. If one of the coordinates changes by 2 or more from each grid point to the next, there are at most 12 grid points on the line. That is fewer than 19, so nothing comes back, and two points is the most here as well. This leaves the diagonals, where two or three coordinates change by 1 each time, and only those with more than 19 grid points.

Claude also went through all the other surfaces without x², y² and z² for the primes 17 and 19, leaving out the ones with whole lines on them. A program took points out of each surface until no line had more than two. The work was split into parts, and only the surfaces with the most points left in each part went on to the next step, where the program swapped points and added new ones. None of them ended up with more than 616 points for n = 24. For n = 23 the most was 565. For n = 22 it was 518, until a later check found [520](corrections/README.md) on a surface that the program had passed over. The sets on the front page are still better for both of these sizes. The program is not included here, and it may have missed the best choice of points, so this doesn't prove that there is nothing more to find.

## Why no three are on a line

The proofs use four standard facts about an odd prime p:

- An equation of degree two or lower has at most two solutions modulo p, unless all its coefficients are 0.
- −1 is not a square modulo p when p ≡ 3 (mod 4).
- −3 is not a square modulo p when p ≡ 2 (mod 3).
- When p ≡ 3 (mod 4), X² + Y² ≡ k has p + 1 solutions for every k that is not 0.

Let (u, v, w) be the shortest whole-number step along a line and (x₀, y₀, z₀) one of its grid points. The others are (x₀ + ut, y₀ + vt, z₀ + wt) for whole numbers t. Put this into the formula and you get an equation modulo p in t, of degree two at most.

**n = p − 2.** The numbers u, v and w can be negative, but they are all smaller than p in size. They are not all 0, so they are not all 0 modulo p either. Two grid points on the line have values of t that differ by less than p. Three points in the set would therefore give three solutions, and all the coefficients would have to be 0. Write X, Y, Z for 2x₀ + 3, 2y₀ + 3 and 2z₀ + 3. Then

    u² + v² + w² ≡ 0,   uX + vY + wZ ≡ 0,   X² + Y² + Z² ≡ 1.

One of u, v and w is not 0 modulo p, say w (the three play the same role). Put this into (u² + v²)(X² + Y²) = (uX + vY)² + (uY − vX)², and it becomes −w² ≡ (uY − vX)². Then −1 would be a square modulo p, and it is not.

**n = p − 1.** Again three points in the set would mean that all the coefficients are 0. The coefficient of t² is q = u² + v² + w² − uv − vw − wu, and 4q = (2u − v − w)² + 3(v − w)². Since −3 is not a square modulo p, q ≡ 0 only if u ≡ v ≡ w. The three are not all 0 modulo p, so then none of them is. But the coefficient of t is now −3u, and that is not 0 modulo p, because p is not 3.

**n = p + 1.** Take a line with at least three grid points, and start it at the first one, so that t = 0, 1, 2 and so on. Then u, v and w are at most p/2 in size. Now t can be as large as p, but only if u, v and w are all 0, 1 or −1.

If u = v = 0, the points of the set on the line have the same z modulo p, and there are at most two of them.

Otherwise the coefficient of t² is c(u² + v²), which is not 0 because −1 is not a square. So there are at most two solutions modulo p, and three points on the line are possible only if two of them are t = 0 and t = p. Then every coordinate that changes along the line starts at 0 or p. This gives ux₀ + vy₀ ≡ 0, and since t = 0 is a solution, the equation becomes

    t (c(u² + v²)t − w) ≡ 0.

If w = 0, only t ≡ 0 solves it, and there is no third point between the two ends. If w is 1 or −1, then z₀ ≡ 0, so c(x₀² + y₀²) + d ≡ 0. At least one of x₀ and y₀ is 0 modulo p, so −d/c is the square of the other one. But c and d were chosen so that −d/c is not a square.

**n = 24 with p = 19.** Here some lines do get three or four points before the repair, and it takes a check program to show that none are left afterwards. What is proved here is what the section above uses: no line has more than two solutions modulo 19, and a line along an axis has at most one. The equation for t has degree two at most, and along an axis it has no t², so it is enough to show that its coefficients are never all 0. Write D, E and F for x − y, z − 2 and x + y − z − 2. Then the equation of the surface becomes D² + E² − F² ≡ 2. Let d, e and f be the changes in D, E and F from one grid point on the line to the next. If all the coefficients were 0, then

    d² + e² ≡ f²,   dD + eE ≡ fF,   D² + E² ≡ F² + 2.

Put this into (d² + e²)(D² + E²) = (dD + eE)² + (dE − eD)², and it becomes 2f² ≡ (dE − eD)². But 2 is not a square modulo 19 (the squares are 0, 1, 4, 5, 6, 7, 9, 11, 16 and 17), so f ≡ 0. Then d² + e² ≡ 0, and since −1 is not a square either, d ≡ e ≡ 0. Then u, v and w would all be 0 modulo 19 as well. But (u, v, w) is the shortest whole-number step along the line, so 19 can't divide all three.

## The number of points

**n = p − 2.** Count the solutions of X² + Y² + Z² ≡ 1 modulo p. For a fixed Z, the equation X² + Y² ≡ 1 − Z² has one solution if Z ≡ ±1 and p + 1 solutions otherwise. That makes 2 + (p − 2)(p + 1) = p² − p. When x runs from 0 to p − 3, the number 2x + 3 takes every value modulo p except 1 and −1. Only the six solutions (±1, 0, 0), (0, ±1, 0) and (0, 0, ±1) contain one of these.

**n = p − 1.** Along every line in the direction (1, 1, 1) the equation has degree one, so modulo p there is exactly one solution on each of these p² lines. The grid lacks the solutions where x, y or z is −1. With x ≡ −1 the equation becomes y² + z² − yz ≡ 0, and y ≡ z ≡ 0 is the only solution. The three missing points are (−1, 0, 0), (0, −1, 0) and (0, 0, −1).

**n = p + 1.** Each of the (p + 1)² pairs (x, y) has one height z from 0 to p − 1. It also has z = p when x² + y² ≡ −d/c. This circle has p + 1 solutions modulo p, since −d/c is not 0. None of them has x ≡ 0 or y ≡ 0, because −d/c is not a square. So each of them matches exactly one pair (x, y), and the total is (p + 1)² + (p + 1).

## The numbers that are not in bold

The other numbers in the Surface method and Symmetry search columns on [the front page](README.md) have no file here. These commands make the sets, and verify.py can check them too. The last one takes several minutes.

| n | Points | Command |
| --: | --: | :-- |
| 14 | 223 | `./quadric 14 17 1 201427 out.txt` |
| 15 | 268 | `./quadric 15 17 1 201058 out.txt` |
| 16 | 289 | `./quadric 16 17 1 201217 out.txt` |
| 17 | 338 | `./quadric 17 19 1 202284 out.txt` |
| 18 | 360 | `./quadric 18 19 1 147 out.txt` |
| 19 | 386 | `./quadric 19 23 1 201316 out.txt` |
| 20 | 438 | `./quadric 20 23 1 202082 out.txt` |
| 21 | 488 | `./search 21 tetra 1500 1 1000 out.txt` |
| 22 | 524 | `./search 22 tetra 1500 1 1002 out.txt` |
| 23 | 537 | `./quadric 23 23 1 200541 out.txt` |
| 24 | 596 | `./search 24 tetra 8000 1 3 out.txt` |

We computed the baselines for n = 20, 21 and 22 by taking a contiguous, axis-aligned block of each size in the grid of side 23 and maximizing the count over the choices below. The known set for 23 has the points with z ≡ x² − dy² (mod 23), where d is not a square, and d = 7 attains all three maxima. For example, lower corners (2, 2, 3), (1, 0, 2) and (0, 1, 1) give 372, 424 and 484, respectively. For n = 24 the baseline is the whole set for 23, which has 529 points. The following check includes every nonsquare d and every block that fits inside the grid.

```sh
python3 -c "
p = 23
squares = {x*x % p for x in range(p)}
for n in (20, 21, 22):
    cuts = range(p - n + 1)
    print(n, max(sum(a <= x < a + n and b <= y < b + n and c <= (x*x - d*y*y) % p < c + n
                     for x in range(p) for y in range(p))
                 for d in range(p) if d not in squares for a in cuts for b in cuts for c in cuts))"
```

The front page also says how far the search program got for n = 8 to 13. These commands give 94, 116, 138, 164, 194 and 222 points.

    ./search 8 none 1000 1 9 out.txt
    ./search 9 diag 1000 6 1 out.txt
    ./search 10 diag 1000 1 1 out.txt
    ./search 11 diag 1000 1 1 out.txt
    ./search 12 diag 1000 1 1 out.txt
    ./search 13 diag 1000 1 2 out.txt
