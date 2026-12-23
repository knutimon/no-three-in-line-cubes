# Cubes just below a prime side length

This note and the proofs in it were written by Codex, an AI tool from OpenAI. No mathematician has checked them yet.

Let a(n) be the maximum number of points in {0,…,n−1}³ with no three on a Euclidean line. For **every odd prime p** we obtain

- a(p−1) ≥ p²−3,
- a(p−2) ≥ p²−p−6.

These are direct constructions. At p = 23 the counts are 526 and 500. The two files for sides 22 and 21 contain larger sets. The 532 points for side 22 started from [a different set of 526 points](formula.md). That one has room for four more points. The sets of 526 points that the first construction below gives have room for none.

The starting idea for the first bound is the graph of an anisotropic quadratic form, as in [Kudriashov, Proposition 3.1](https://arxiv.org/abs/2609.25133). The argument below chooses coordinates so that very few points fall in the layers we discard. For background on elliptic quadrics and tangent planes see [M. Brown, (Hyper)ovals and ovoids in projective spaces, Section 3](https://cage.ugent.be/~fdc/intensivecourse2/brown_2.pdf#page=20). No assertion of historical priority is intended.

## Setup

Work in the field of residues modulo p. Choose t with t²−1 a nonsquare, and set d = 1−t². To see that such t exist, count the solutions to r² = t²−1. There are p−1 solutions since (t−r)(t+r) = 1 and 2 is invertible. Each t gives zero, one or two solutions, with one precisely at t = ±1. Thus (p−1)/2 choices give none. In particular d is nonzero and the form Q(u,v) = u² + d v² vanishes only at (0,0).

When we pass from residues to a grid we use least nonnegative representatives. A Euclidean collinear triple of grid points would remain collinear modulo p, since all two-by-two minors of the two displacement vectors vanish over the integers. The three points remain distinct because the side length is at most p.

## Removing one layer from each axis

For all u,v take the triples

    (Q(u,v) − 1, Q(u−1,v) − 1, Q(u,v−1) − 1).

This is an invertible affine image of the graph (u,v,Q(u,v)). Subtracting the first coordinate from the next two gives 1−2u and d(1−2v), which recover u and v. A vertical line meets the graph in at most one point. On any other line the coefficient of the quadratic term in the graph equation is Q applied to a nonzero horizontal direction. It cannot vanish. Such a line meets the graph at most twice.

Discard triples with any coordinate equal to −1. By the property of Q, exactly the three parameter pairs (0,0), (1,0) and (0,1) disappear. This leaves p²−3 points in the desired cube.

## Removing two layers from each axis

Start with X² + Y² + d w² = 1. Use coordinates (X,Y,Z) where Z = tX + d w. This change is invertible. The identity

    X² + d w² = Z² + d (X−t w)²

shows that the sections at Z = ±1 each consist of one point. The same holds at X = ±1 and Y = ±1 by the property of Q. In (X,Y,Z) coordinates the six points are ±(1,0,t), ±(0,1,0) and ±(t,0,1). They are distinct since t ≠ ±1.

If three points of the surface were collinear, substitution along their line would give a polynomial of degree at most two with three roots, so the entire line would lie on the surface. If X varies, the line must pass through both points at X = ±1. Their midpoint is the origin, which is off the surface. The same argument applies to varying Y or Z, exhausting all directions.

For fixed X = ±1 there is just one pair (Y,w). For every other X there are p+1 pairs. Indeed, Y²+d w² is the norm of Y + w√(−d) from the field of p² elements. On its cyclic multiplicative group the norm is the power p+1, with kernel of order p+1 and image of order p−1. Thus every nonzero value has p+1 preimages. The total count is 2+(p−2)(p+1) = p²−p.

Apply the same affine map s ↦ (s−3)/2 on each coordinate. The two excluded values 1 and −1 become −1 and −2. Removing the six points leaves p²−p−6 points with representatives in {0,…,p−3}.

Run `python3 examples.py` for direct integer checks of both constructions at all odd primes through 43. These finite checks illustrate the general argument.
