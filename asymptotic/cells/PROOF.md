# Shifted cells for the no-three-in-line problem in the integer cube

[Research note and credits](README.md) · [Lean sources](lean/README.md) · [Finite checks](checks/README.md) · [PDF](shifted-cells.pdf)

**Research note, 29 December 2026.** Produced primarily by AI (OpenAI Codex and Anthropic Claude) under the direction of Knut-Martin Rasmussen. This work has not been peer reviewed.

## 1. The bound and the construction

**Theorem.** Write $a(n)$ for the maximum cardinality of a subset of $\lbrace 0,\ldots,n-1\rbrace^3$ containing no three distinct points on a line in $\mathbb R^3$. Directions and spacings are unrestricted. Then

$$
\liminf_{n\to\infty}\frac{a(n)}{n^2}\ge \frac{113035}{104544}=1.0812193908\ldots
$$

For example, every sufficiently large side admits at least $1.081219 n^2$ points. The decimal $1.08122$ rounds upward and would be a stronger assertion if used as an exact lower bound.

**Method.** We lift a finite-field surface described by Umit Kaan Usta, in the coordinates of 00sodj's CubeDensity. Several integer lifts of one residue can be retained. A pair of lifts forces any potential third point into a reflected region. We choose a shifted grid of tetrahedra so that all these exclusions can be checked exactly on a finite table, independently of the prime.

Fix integers $1\le M\le L<2M$ and a centre $C\in\mathbb Z^3$ measured in cell units. For an integer origin $a\in\lbrace 0,\ldots,L-1\rbrace^3$ a cell is $a+T_e$. Here $T_e$ is the region of $(0,1)^3$ where the three coordinates are distinct and have the prescribed ranks, rank 0 denoting the smallest. In order from $e=0$ to $5$ the rank triples are

$$
(0,1,2),\ (0,2,1),\ (1,0,2),\ (1,2,0),\ (2,0,1),\ (2,1,0).
$$

Choose $N$ distinct cells. We will show that passing the test in Section 3 suffices for a lower bound of $N/(6ML^2)$. The two instances use $(M,L)=(20,24)$ and $(36,44)$.

Let $p>4$ be prime and choose a nonsquare $k$ in $\mathbb F_p$. Put

$$
Q(x,y,z)=yz+zx-2xy,\qquad F=2Q=z^2-(2x-z)(2y-z).
$$

Keep precisely the $X\in\mathbb Z^3$ with $F(X)=k$ modulo $p$ for which $U=C+MX/p$ lies in a chosen cell. Thus no boundary points are used. Each coordinate satisfies

$$
(L-C_i)p/M > X_i > -C_i p/M.
$$

At the end translate every point by the same integer vector with coordinates $\lfloor C_i p/M\rfloor$. The translated coordinates are integers strictly between $-1$ and $Lp/M$. A cube of side $\lfloor Lp/M\rfloor+2$ suffices. This translation preserves collinearity and cardinality. Doing the geometry before translation keeps the centre exact.

## 2. Why a triple forces a reflection

**The surface contains no affine line.** If $z$ varies along such a line, use it as parameter. Then $z^2-k$ factors as a product of two polynomials of degree at most one. As $k$ is a nonsquare, this is impossible. If $z$ is constant, the product of the two affine factors is a nonzero constant. Both factors must be constant, so the line would be a point. These identities hold as polynomial identities since $p>2$.

Restricting $F-k$ to any line gives a polynomial of degree at most two. Three distinct zeros would force the entire line to lie on the surface. In a direction $d$ with $Q(d)=0$ the degree is at most one, so even two distinct zeros are impossible.

**A repeated residue.** Collinear integer points have zero cross product of their difference vectors. The identity survives reduction modulo $p$. If a difference is nonzero in the field, division by one of its nonzero components shows that the other difference is a scalar multiple. Three distinct residues would therefore violate the surface property.

All three residues cannot be equal either. Two chosen points differ by less than $(L/M)p<2p$ in each coordinate, so one residue gives at most two values in each coordinate. On a line, any nonconstant coordinate takes three distinct values at three distinct points.

Thus exactly two points have the same residue. Write them as $X$ and $X+pd$, where each component of $d$ is $0$ or $\pm 1$ and its first nonzero component is $1$. The third point is $W=X+md$ with integer $m$ since one component of $d$ is $1$. Also $p$ does not divide $m$. If $U=a+u$ with $u\in T_e$, then $U+Md$ has the same fractional part. Both $(a,e)$ and $(a+Md,e)$ must be chosen.

**The forced location.** For $d=(i,j,l)$ set $b=(l-2j,l-2i,i+j)$. Expanding $Q(W)=Q(X)$ modulo $p$ and cancelling $m$ gives

$$
mQ(d)+b\cdot X\equiv 0\pmod p.
$$

The case $Q(d)=0$ has already been excluded. For every remaining selected pair we require that $Q(d)$ divide every component of $b$. The test rejects any failure. Now $v=-b/Q(d)$ is integral and $1\le |Q(d)|\le4<p$. Thus $m=v\cdot X+Jp$ for some $J\in\mathbb Z$. Substitution gives

$$
C+MW/p=a+d\bigl(v\cdot(a-C)+JM\bigr)+H_d(u),\qquad H_d(u)=u+d(v\cdot u).
$$

Since $v\cdot d=-2$, the map $H_d$ is its own inverse. It carries the open tetrahedron onto the interior of the tetrahedron spanned by its four image vertices.

## 3. Checking the finite tables

**Encoding.** Each file has $6M^3$ bytes. For $0\le x,y,z<M$ and $0\le e<6$ use byte $6((xM+y)M+z)+e$, starting at zero. A set bit at index $t=t_0+2t_1+4t_2$ selects the cell of rank index $e$ with origin $(x,y,z)+M(t_0,t_1,t_2)$. The test checks all origins against the side $L$. Since $L<2M$, every pair from Section 2 occurs among two set bits of a single byte. Order the origins lexicographically to orient $d$.

**Candidate targets.** For each pair with $Q(d)\ne 0$, test divisibility as above. List all integer vectors $s$ and rank indices $f$ for which $H_d(T_e)$ could meet $s+T_f$. The four vertices of the closed source are zero, the unit vector of the largest rank, the sum of the unit vectors of the two largest ranks, and $(1,1,1)$. All image vertices are integral. If their minimum and maximum in a coordinate are $A,B$, then $A\le s_i<B$ is necessary for an interior intersection.

For each candidate, project both tetrahedra onto nonzero cross products of pairs of edge vectors, including edges from the same tetrahedron. Interior points project strictly between the extrema on the vertices. Disjoint intervals or a single shared endpoint rule out an interior intersection. Only such a separation permits rejection. Missing a separating axis could retain an extra candidate, which is safe. All these calculations use integers.

Put $y=a+d(v\cdot(a-C))+s$. For the first index $i$ with $d_i=1$, enumerate

$$
-\lfloor y_i/M\rfloor\le J\le\lfloor(L-1-y_i)/M\rfloor.
$$

Check the other two coordinates of $y+JMd$ as well. Reject the table if any in-range cell $(y+JMd,f)$ is selected. The formula in Section 2 puts any third point in exactly such a selected cell. Thus a passing table excludes every triple.

**Computer-assisted step.** The two tables give the following exact counts. Pairs omit directions with $Q(d)=0$. Targets count in-range tests with multiplicity.

| $M$ | $L$ | $C$ | Cells $N$ | Pairs | Targets | Conflicts |
|---:|---:|:---|---:|---:|---:|---:|
| 20 | 24 | (2, 12, 12) | 74,661 | 5,376 | 9,099 | 0 |
| 36 | 44 | (4, 22, 22) | 452,140 | 38,816 | 76,522 | 0 |

The independent integer checker examines all six relevant directions and all six ranks. Replacing the centres by $(2,2,2)$ and $(4,4,4)$ gives 1,480 and 10,772 conflicts respectively. The [check programs and binary tables](checks/README.md) reproduce these figures. Lean separately proves that the lists cover every possible target and that both tables pass.

## 4. Counting the points

**A distribution estimate.** Let $S$ be the surface $F=k$ in the field and let $W=\lbrace 0,\ldots,h-1\rbrace^3$ with $h\le p$ and $b=h^3\ge p^2$. If $D,T$ are sets in the field space with $D+W\subseteq T$, then

$$
|S\cap T|\ge |D|/p-2p^{3/2}.
$$

Indeed $|S|=p^2-p$ by choosing $z$ and a nonzero value of $2x-z$. Two translates by different vectors meet in at most $p+1$ points. Subtract their equations to get a plane with nonzero normal. In the invertible coordinates $z,u=2x-z,v=2y-z$, the polar form of $z^2-uv$ has determinant $-2\ne 0$, so the normal cannot vanish.

If there is a common point, take the $p+1$ lines in that plane through it. At least one direction lies in the kernel of the derivative of the first equation restricted to the plane. On this line the common point is a double root, and another root would force a whole line on the surface. Each other line adds at most one point. This proves the intersection bound.

Let $R(P)$ count the surface points in $P+W$. Summing over all $p^3$ points $P$ gives

$$
\sum_P R(P)=b(p^2-p),\qquad \sum_P R(P)^2\le b(p^2-p)+b(b-1)(p+1).
$$

Expanding the square gives $\sum_P (R(P)-b/p)^2\le bp^2+3b^2\le4b^2$. By Cauchy-Schwarz, the absolute value of the sum of the signed deviations over $D$, that is $|\sum_{P\in D}(R(P)-b/p)|$, is at most $2bp^{3/2}$. Every counted point lies in $T$ and occurs at most $b$ times. Dividing by $b$ proves the estimate.

**Inside a cell.** Take $h=\lceil p^{2/3}\rceil$. A physical cell $A=(p/M)(a-C+T_e)$ has volume $p^3/(6M^3)$. Let $T$ be its integer points reduced modulo $p$ and $D$ the reductions of those at distance greater than $h$ from the complement in the maximum norm. Reduction is injective within each cell since coordinate differences have magnitude less than $p$. We have $D+W\subseteq T$, even if reduction crosses zero.

Every point at distance greater than $h+1$ from the complement lies in a unit cube whose lower integer corner contributes to $D$. To bound the volume lost, write the cell as the intersection of four open half-spaces. For a face inequality $v\cdot X>c$, distance to its complementary half-space is $(v\cdot X-c)/\lVert v\rVert_1$, by moving against the signs of the components. Fix two coordinates and vary one with largest absolute normal component. The boundary strip has length at most $3(h+1)$ in this coordinate. The two fixed coordinates range over a square of side $p/M$. Hence

$$
|D|\ge p^3/(6M^3)-12(h+1)(p/M)^2.
$$

The distribution estimate now gives at least $p^2/(6M^3)-o(p^2)$ surface points per cell, uniformly in $k$. Distinct open cells are disjoint as sets of integer points, even when residues coincide.

## 5. Passing to all large sides

For each sufficiently large integer $n$, choose the largest prime $p\le M(n-2)/L$. The prime number theorem gives $p/n\to M/L$, since every fixed relative interval $((1-\delta)x,x]$ with $0<\delta<1$ contains a prime for all sufficiently large $x$. The translated points fit in the desired cube. Summing over the fixed number $N$ of cells yields

$$
\liminf_{n\to\infty}\frac{a(n)}{n^2}\ge\frac{N}{6M^3}\left(\frac{M}{L}\right)^2=\frac{N}{6ML^2}.
$$

Inserting the two rows of Section 3 gives

$$
\frac{74661}{6\cdot20\cdot24^2}=\frac{24887}{23040}>\frac{27}{25},\qquad
\frac{452140}{6\cdot36\cdot44^2}=\frac{113035}{104544}.
$$

This proves the theorem. The argument leaves the optimal constant and the existence of a limit open.

**Formal verification.** The function $F$ here is the function called Q in CubeDensity. Lean represents the fractional displacement by the integer vector $pu=MX-p(a-C)$. It proves coverage of the target lists by integer inequalities. It counts a discrete inner region of ordered triples and uses the distribution lemma of 00sodj with error $p^2/H$. For each fixed target strictly below the stated bound it first chooses a sufficiently large $H$, then a prime $p\ge H^3$ in a short relative interval. It uses $h=\lfloor p/H\rfloor+1$ and $s=\lfloor p/M\rfloor-10h$. This gives the same leading term as Section 4.

The [Lean development](lean/README.md) proves the bound with the original definitions of allowable sets and maximum cardinality. It also gives an allowable set of size at least $(113035/104544-\varepsilon)n^2$ for each $\varepsilon>0$ and all sufficiently large $n$. The numerical check programs are independent of this proof.

**Sources and contributions.** [Umit Kaan Usta](https://github.com/umitkaanusta/no-three-in-cube/blob/b4c494acd79c509dd2a609fa3306aeddcf0b7a1f/learnings/latin/main.tex#L35-L51) described the surface. [00sodj](https://github.com/00sodj/no-three-in-line-3d-lean/tree/f182762ef1ba942775bd124080d81f0613e5e878/CubeDensity) developed the lifting, reflection, distribution and prime arguments in CubeDensity for the bound $103/96$.

Under Knut-Martin Rasmussen's direction, Anthropic Claude supplied the shifted centre, tables and initial sketch. OpenAI Codex and its subagents developed the exact grid placement, proofs, checking code and Lean formalization. A Codex subagent and Google Antigravity separately reviewed the written argument for $M=20$. The [contribution statement](README.md#contributions-and-ai-disclosure) details these roles. This work has not been peer reviewed. No priority claim is made.
