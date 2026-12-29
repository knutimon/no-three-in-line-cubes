# A lower bound for the no-three-in-line problem in the integer cube

> **Follow-up.** The [shifted-cell construction](cells/README.md) proves the stronger lower bound $113035/104544$ with a separate [Lean proof](cells/lean/Bound36.lean).

[Contributions, AI disclosure and prior work](README.md#contributions-and-ai-disclosure) · [Lean statement](lean/CubeBound.lean) · [Numerical checks](checks/README.md)

**Theorem.** Let $a(n)$ be the maximum size of a subset of $\lbrace 0,\ldots,n-1\rbrace^3$ with no three distinct points on a common line in $\mathbb R^3$. The restriction applies to every direction and to unequal as well as equal spacings. Then

$$
\liminf_{n\to\infty}\frac{a(n)}{n^2}
\ge \frac{23983}{22308}
=1.075085171\ldots > \frac{43}{40}.
$$

In particular, for every $\varepsilon>0$ and every sufficiently large integer $n$, there is such a set with at least $(23983/22308-\varepsilon)n^2$ points.

The construction starts with [Umit Kaan Usta's finite-field surface](https://github.com/umitkaanusta/no-three-in-cube/blob/b4c494acd79c509dd2a609fa3306aeddcf0b7a1f/learnings/latin/main.tex). We use [00sodj's scaling, reflections, deletion rule, basic count, extra lifts near the center, and distribution argument](https://github.com/00sodj/no-three-in-line-3d-lean/blob/f182762ef1ba942775bd124080d81f0613e5e878/CubeDensity/CubeDensity.lean). We change the lifts for two graphs on four vertices and delete two small boxes near the quarter points. The two changes contribute $4r^3/p$ and $r^3/(4p)$ respectively, up to lower-order terms.

## 1. The surface and the possible lines

Let $p$ be a sufficiently large odd prime, let $r=\lfloor p/11\rfloor$, and choose any quadratic nonresidue $K$ in $\mathbb F_p$. Put

$$
\begin{aligned}
Q(x,y,z)&=z^2-(2x-z)(2y-z)=2xz+2yz-4xy,\\
S&=\lbrace P=(x,y,z)\in\mathbb F_p^3: Q(P)=K\rbrace.
\end{aligned}
$$

This is Usta's equation $XY+YZ+ZX=-K$ with $X=2x$, $Y=2y$ and $Z=-z$. For each $z$, we may choose $2x-z$ freely among the nonzero elements. Then $2y-z$ is uniquely determined and nonzero because $z^2-K\ne 0$. Thus $|S|=p^2-p$, and the projections onto the $xz$ and $yz$ planes are injective. The $xy$ projection is also injective since $x+y=0$ would imply $K=4x^2$, and otherwise the equation is linear in $z$ with nonzero leading coefficient.

A line containing three distinct points of $S$ would lie entirely in $S$, since the restriction of $Q-K$ to a line has degree at most two. If $z$ varies on such a line, take $z$ as the parameter. This would factor the irreducible polynomial $z^2-K$ as a product of two affine linear polynomials. If $z$ is constant, the product $(2x-z)(2y-z)$ is a nonzero constant, forcing both factors to be constant. Both alternatives are impossible. In particular, a direction $D\ne 0$ with $Q(D)=0$ cannot join two distinct points of $S$. In that case the restriction has degree at most one and two roots would again force a whole line.

### Lifts

Call a residue *small* if its centered representative lies in $[-r,r]$. All signs of residues below refer to centered representatives. Write $[v]_p$ for the representative in $\lbrace 0,\ldots,p-1\rbrace$. For $P\in S$ we select a list of subsets $B$ of the coordinate labels $\lbrace x,y,z\rbrace$. Its lift for $B$ has coordinates

$$
L(P,B)_i=[P_i+r]_p+p\cdot\mathbf 1_{i\in B}.
$$

Only small coordinates may belong to $B$. We call membership in $B$ the bit of that coordinate, and write $i,ij,ijk$ for the corresponding subsets. All lifts lie in $\lbrace 0,\ldots,p+2r\rbrace^3$. Reduction modulo $p$ recovers $P$ after subtracting the common shift, and then the three coordinates recover $B$.

### Reduction to a pair of lifts

Three collinear lifts of three distinct residues would reduce to three collinear points of $S$, by reducing the cross product of two differences modulo $p$. Three lifts of the same residue cannot be collinear either. A coordinate varying along the line would take three distinct values, whereas each coordinate has at most two possible values.

It remains to consider two lifts of $P$ and a lift of $T\ne P$. The difference of the two lifts of $P$ is $pD$ with $D\in\lbrace 0,\pm1\rbrace^3$ nonzero. Every integer point on their line differs from the first lift by an integer multiple of $D$, since some component of $D$ is $\pm1$. Thus $T=P+tD$ in the field for some nonzero $t$.

The lists below use only the following directions, up to overall sign.

* A coordinate axis or $(1,1,1)$ has $Q(D)=0$ and is already excluded.
* A *positive diagonal* changes two coordinates equally and keeps coordinate $i$ fixed. Its only possible second residue is $R_i(P)$.
* A *negative diagonal* changes two coordinates by opposite amounts. In our lists it occurs only with $i=x$ or $i=y$ fixed. Its only possible second residue is $N_i(P)$.

For $P=(x,y,z)$ the maps are

$$
\begin{aligned}
R_x(P)&=(x,x-z,x-y),\\
R_y(P)&=(y-z,y,y-x),\\
R_z(P)&=(z-y,z-x,z),\\
N_x(P)&=(x,z-3x,y+3x),\\
N_y(P)&=(z-3y,y,x+3y).
\end{aligned}
$$

These formulas follow by substituting $P+tD$ into $Q(P+tD)=Q(P)$ and taking the second root, counted with multiplicity. For example, for $D=(0,1,1)$ the difference is $2t(t+y+z-x)$, and for $D=(0,1,-1)$ it is $-2t(t+y-z+3x)$. All five maps are involutions preserving $Q$.

The fixed coordinate of a lift on the line must agree as an integer, so its bit must also agree. On a positive diagonal the integer difference of the two changing coordinates is constant along the line. We will use this last condition to rule out collisions even when the fixed bits agree.

## 2. The basic rule and count of 00sodj

For a residue $P$ let $A$ consist of the labels of its small coordinates, called the *active* coordinates. Let $H$ consist of the labels $i$ for which the difference of the other two coordinates is small. Write $m=|A|$ and $u=|H|$.

Make a graph with four distinct vertices labeled $0,x,y,z$, assigned the values $0,P_x,P_y,P_z$ even if some values coincide. Join two vertices when the difference of their values is small. Give the edge $0i$ and the opposite edge $jk$ the same label $i$. Thus $A$ records the edges at the root $0$ and $H$ the opposite edges. The formulas for $R_i$ show that the graph of $R_i(P)$ is obtained by interchanging $0$ with $i$ and $j$ with $k$. This preserves the edge labels. In particular, the four graphs for $P,R_x(P),R_y(P),R_z(P)$ visit each choice of root once, with multiplicities if some residues coincide.

### The lists before the changes

Delete a residue, meaning that it has no lifts, if

$$
(m=0\ \text{and}\ u\ge 2)\quad\text{or}\quad(m=1\ \text{and}\ u=3).
$$

Let $E$ denote these residues. For every remaining residue apply the following rule, always ordering the two labels $j,k$ other than $i$ alphabetically.

* For $m=0$ take $\varnothing$. For $m=1$ take $\varnothing$ and the active singleton.
* For $m=2$ let $i$ be inactive. Take $\varnothing,j$ and also take $jk$ if $R_i(P)\in E$.
* For $m=3$ we have $u\ge1$ since two of the three small coordinates lie on the same side of zero. If $u=1$, choose the unique $i\in H$. Then $R_i(P)\in E$. If $u\ge2$, choose the first label $i$ whose value is close to both other coordinates, meaning that both differences are small. In this case $R_i(P)$ also has three active coordinates and makes the same choice of $i$. The choice is unique for $u=2$ and is $x$ for $u=3$. On the two remaining coordinates use $\varnothing,j,jk$. Set the common bit of $i$ to one if $P$ is lexicographically smaller than $R_i(P)$ using the representatives $[\cdot]_p$, and to zero otherwise.

The only pairs in these lists changing two coordinates are positive diagonals. Whenever $R_i(P)\ne P$, they lead to a deleted residue or to a residue using the opposite fixed bit.

Finally, if $m=2$ with inactive $i=x$ or $y$ and $N_i(P)\in E$, add the lift $z$. Its pairs with the previous lifts are axis pairs or a negative diagonal to a deleted residue. This proves validity of the basic construction including these extra lifts.

### Counting the basic lifts

Let $g$ count the lifts **before** adding the extra lift $z$. At each root put

$$
\ell=g+\binom m2-1-m-2\mathbf 1_{u=3}.
$$

The sum of $\ell$ over the four choices of root is nonnegative. Here is a direct check. At a vertex of degree $m$ in a graph with $e$ edges we have $u=e-m$. For $m=2$, the test for the third lift asks whether the unique nonneighbor would be deleted as a root. For the unrealizable case $m=3,u=0$ set $g=2$ as in the fallback case of the Lean definition. These rules give the following table, with contributions in order of increasing degree.

| Graph on four vertices | Degrees | Four values of $\ell$ | Sum |
|---|---|---|---:|
| Empty | 0, 0, 0, 0 | 0, 0, 0, 0 | 0 |
| One edge | 0, 0, 1, 1 | 0, 0, 0, 0 | 0 |
| Two disjoint edges | 1, 1, 1, 1 | 0, 0, 0, 0 | 0 |
| Two adjacent edges | 0, 1, 1, 2 | −1, 0, 0, 1 | 0 |
| Triangle and isolated vertex | 0, 2, 2, 2 | −3, 1, 1, 1 | 0 |
| Path of length three | 1, 1, 2, 2 | 0, 0, 0, 0 | 0 |
| Three-edge star | 1, 1, 1, 3 | 0, 0, 0, 1 | 1 |
| Four-cycle | 2, 2, 2, 2 | 0, 0, 0, 0 | 0 |
| Triangle with a leaf | 1, 2, 2, 3 | −4, 1, 1, 2 | 0 |
| Complete graph minus one edge | 2, 2, 3, 3 | −2, −2, 2, 2 | 0 |
| Complete graph | 3, 3, 3, 3 | 0, 0, 0, 0 | 0 |

Each $R_i$ permutes $S$, so summing the four-root inequality gives $4\sum_{P\in S}\ell(P)\ge0$. Each projection onto two coordinates misses just $p$ pairs. Consequently, with sums over $S$,

$$
\sum m=3(2r+1)p+O(p),\qquad
\sum\binom m2\le3(2r+1)^2.
$$

By applying $R_x$, the count of $u=3$ equals the count of points where $y,z,y-z$ are all small. Among the $(2r+1)^2$ pairs in $[-r,r]^2$, exactly $r(r+1)$ have $|y-z|>r$. Here $2r<p/2$ prevents wraparound. At most $p$ further pairs are missing from the projection. We obtain

$$
\begin{aligned}
\sum g
&\ge |S|+\sum m-\sum\binom m2+2|\lbrace P\in S : u=3\rbrace|\\
&\ge p^2+6rp-6r^2-O(p).
\end{aligned}
$$

## 3. Changing the lists

### Two graphs

Replace the lists of Section 2 for the following two graphs. As before, $j,k$ are the two labels other than $i$ in alphabetical order.

**Complete graph minus one edge.** Let $i$ label the missing edge.

* At $(m,u)=(3,2)$ use $\varnothing,j,ij,ijk$.
* At $(2,3)$ the coordinate $i$ is inactive. Use $k,jk$ if $P_i>0$ and $\varnothing,k$ if $P_i<0$.

**Triangle with a leaf.** Let $i$ label the edge incident to the leaf.

* At $(3,1)$ use $\varnothing,i,ij,ijk$ if $P_i>0$. If $P_i<0$, complement all three bits in each of those four subsets. Here $P_i$ cannot be zero, since its differences from the other two small coordinates are large.
* At $(2,2)$ let $a$ be the active coordinate other than $i$, and $b$ the inactive one. Use $\varnothing,a,ia$ if $P_b<0$ and $\varnothing,i,ia$ if $P_b>0$.
* At $(1,3)$ keep the leaf deleted.

In the $(2,2)$ row, $i$ is the unique element of $A\cap H$. A four-cycle without a diagonal is impossible in this geometry. Indeed, lift the vertices along three consecutive short edges to real numbers in an interval of length at most $3r<p/2$. All distances between lifted vertices now agree with circular distances. Both neighbors of the least value lie within $r$ to its right, so they are also neighbors of each other.

### Checking the pairs

Each of the replacement lists is a chain under inclusion. A pair differing in three bits therefore has direction $(1,1,1)$ up to sign. Apart from axes, only positive diagonals remain to be checked.

Consider a positive diagonal from a residue with three active coordinates to one with two. Among the two varying coordinates at the target, write $B$ for the centered value of the inactive coordinate and $C$ for the other value. The reflection formula gives $r<|B|\le2r$ and $|C|\le r$. The source pair has equal bits on its two varying coordinates at each endpoint, so their integer coordinate difference has absolute value at most $2r$. The inactive target coordinate is $B+r$ for $B>r$ and $B+r+p$ for $B < -r$. Thus a collision requires

$$
\text{bit of }C=
\begin{cases}
0 & \text{if }B>r,\\
1 & \text{if }B < -r.
\end{cases}
$$

The other bit choice would make the absolute difference at least $p-3r>2r$.

For the **complete graph minus one edge**, the two positive diagonals from $(3,2)$ have fixed bit $j=1$ or $k=0$. Both targets have inactive $i$. If the target value of $i$ is positive, the two respective possibilities for a collision are the subsets $j$ and $\varnothing$. If it is negative, they are $jk$ and $j$. In both cases the target list excludes both possibilities. The $(2,3)$ lists have only axis pairs.

For the **triangle with a leaf**, the diagonal from $(2,2)$ leads to the deleted leaf because $R_b$ moves the root there. From $(3,1)$ the pair with fixed $i$ also leads to the leaf. The remaining diagonal has fixed bit $k=0$ when $P_i>0$. At its target $R_k(P)$, the inactive coordinate $j$ has value $P_k-P_i < -r$, since the difference is large and $P_k\le r$. A collision would require $i=1$ and $k=0$, hence the subset $i$, which is excluded. For $P_i<0$ the fixed bit is $k=1$, the inactive target value is positive, and the forbidden subset $k$ is excluded.

Both graph types are invariant under all three positive reflections, so positive diagonals from other graphs cannot enter them. Negative diagonals from Section 2 still lead to deleted residues.

### Counting the change

At a two-active-coordinate root in either graph the inactive coordinate is within distance $2r$ of zero along a path of two edges. Suppose first that $x$ is inactive, so $r<|x|\le 2r$. At $N_x(P)$ the differences from $x$ to the other coordinates are $4x-z$ and $-2x-y$. Their absolute values are greater than $r$ and at most $9r<p-r$, so neither is small modulo $p$. Thus $N_x(P)\notin E$. Interchanging $x$ and $y$ gives the same conclusion when $y$ is inactive. There is no extra lift of Section 2 to lose in either graph.

For $(2,3)$ the basic rule had two lifts because $R_i(P)$ also has two active coordinates. For $(2,2)$ it had three because $R_b(P)$ is deleted. The counts at these roots are unchanged. At each three-active-coordinate root of the two graphs we now have four lifts in place of three. The gain is exactly one per point of $S$ with $m=3$ and $u<3$.

### Two boxes

Use the representatives in $[0,p-1]$ and let $\mathcal B$ be the union of the two closed boxes of half-side length $r/4$ centered at

$$
(p/4,p/4,3p/4),\qquad (3p/4,3p/4,p/4).
$$

Delete every $T\in S\cap\mathcal B$. All three coordinates are large, and only $x-y$ among the three differences is small. Thus $(m,u)=(0,1)$ and each deletion costs one lift.

For each such $T=(x,y,z)$, both $N_x(T)$ and $N_y(T)$ have exactly two active coordinates. Indeed, the four expressions $z-3x,y+3x,z-3y,x+3y$ are integer multiples of $p$ at the centers and deviate by at most $r$ throughout the boxes. Each fixed coordinate has distance at least $(p-r)/4>2r$ from zero, so neither image lies in a replacement graph.

Add the lift $z$ at each of these two images, keeping the original positive-diagonal rule. For each added lift the only new non-axis pair is a negative diagonal leading to the deleted $T$. Neither image already had this extra lift, since $T\notin E$. Each map is injective and the two image sets have different inactive axes, so all additions are distinct. The net gain is one per point of $S\cap\mathcal B$.

Together with Section 1, this proves that the final set has no collinear triple in $\mathbb R^3$.

## 4. Counting points in space

We give the distribution argument of 00sodj to justify the volume computations. Let $D$ be a fixed region in the unit cube bounded by finitely many planar faces. Represent points of $S$ in $[0,p-1]^3$ and divide by $p$. The number in $D$ is

$$
p^2\mathrm{vol}(D)+o(p^2).
$$

This remains true if each bounding plane is displaced by $O(1/p)$ after scaling. We can cut a region crossing a boundary of the cube into pieces. All estimates are uniform in the nonresidue $K$.

### Distribution lemma

Two distinct translates of $S$ intersect in at most $p+1$ points. Translate one of them back to $S$ and subtract the two quadratic equations. The result is an affine plane equation with nonzero normal, since $Q$ is nondegenerate in the invertible coordinates $z,2x-z,2y-z$ over a field of odd characteristic. If the intersection contains $P$, there are $p+1$ directions in the plane through $P$, each giving at most one further point. At least one direction has zero directional derivative of $Q$ at $P$, since the space of directions in the plane is two-dimensional. That direction gives no further point, for the restriction of $Q-K$ has a double root at $P$ and cannot vanish on the whole line. This proves the bound including $P$.

Put $h=\lceil p^{2/3}\rceil$, $W=\lbrace 0,\ldots,h-1\rbrace^3$ and $M=h^3$. Let $N(P)$ count the points of $S$ in $P+W$ modulo $p$. Summing over all $p^3$ residues and separating equal and unequal shifts gives

$$
\begin{aligned}
\sum_P N(P)&=M(p^2-p),\\
\sum_P N(P)^2&\le M(p^2-p)+M(M-1)(p+1),\\
\sum_P\bigl(N(P)-M/p\bigr)^2&\le Mp^2+3M^2=O(M^2).
\end{aligned}
$$

For every set $U$ of residues, Cauchy–Schwarz therefore gives

$$
\frac1M\sum_{P\in U}N(P)=\frac{|U|}{p}+O(p^{3/2}).
$$

Take $U$ to be the grid points in $D$ after shrinking it by $h/p$ in the maximum norm. Every point counted on the left lies in the original region and receives total weight at most one. Shrinking and rounding affect only $O((h+1)p^2)$ grid points near the finitely many faces. This follows by bounding the thickness of each boundary layer along a coordinate where the face normal has largest absolute component. The allowed $O(1/p)$ shifts of the planes have the same error bound. Dividing the grid count by $p$ gives an error $O(p^{5/3})=o(p^2)$ from the volume term. This proves the lower bound. Applying it to the complement and using $|S|=p^2-p$ gives the upper bound.

For the regions below we give volumes in the original coordinates of side $p$. Thus a volume $V$ contributes $V/p+o(p^2)$ points of $S$. The condition $r/p=1/11+O(1/p)$ justifies using the lemma for these regions.

### The extra lifts in Section 2

Near $(p/2,p/2,p/2)$ write

$$
x=p/2+rt,\qquad y=x+rv,\qquad z=x+rw.
$$

Impose $|t|\le1/2$ and

$$
|v|,\ |w|,\ |v+4t|,\ |w-2t|\le1.
$$

All coordinates are large and at least two differences are small, so each point $T$ of $S$ here belongs to $E$. At $N_x(T)$ the two changing coordinates are $r(w-2t)$ and $r(v+4t)$ modulo $p$. Only $x$ is inactive, and the extra lift is present. At fixed $t$ the lengths of the allowed intervals in $v,w$ are $2-4|t|$ and $2-2|t|$. The volume is

$$
r^3\int_{-1/2}^{1/2}(2-4|t|)(2-2|t|)\ \mathrm{d}t=\frac53r^3.
$$

Interchanging $x$ and $y$ gives an equal volume for $N_y$. Both maps are injective and their images have different inactive coordinates. Thus Section 2 contributes at least $(10/3)r^3/p+o(p^2)$ extra lifts beyond $\sum g$.

### The two changes

The residues with $m=3,u<3$ fill the portion of $[-r,r]^3$ where the range of the three coordinates exceeds $r$. For each of the six orderings and a fixed range $t$, the minimum varies over an interval of length $2r-t$ and the middle coordinate over one of length $t$. Ties have zero volume. Thus the volume is

$$
6\int_r^{2r}(2r-t)t\ \mathrm{d}t=4r^3.
$$

The two boxes have total volume $2(r/2)^3=r^3/4$. Each region contributes one net lift per point of $S$. Combining all terms gives

$$
a(p+2r+1)\ge p^2+6rp-6r^2+
\left(\frac{10}{3}+4+\frac14\right)\frac{r^3}{p}+o(p^2).
$$

## 5. Passing to all large side lengths

For each sufficiently large $n$, take the largest prime $p\le 11(n-1)/13$. The prime number theorem gives $p/n\to11/13$ since every fixed relative interval $((1-\delta)X,X]$ with $0<\delta<1$ contains a prime for all sufficiently large $X$. Now $r=\lfloor p/11\rfloor$ gives $p+2r+1\le n$, so the construction fits inside the required cube. Dividing by $n^2$ gives

$$
\begin{aligned}
\liminf_{n\to\infty}\frac{a(n)}{n^2}
&\ge \left(\frac{11}{13}\right)^2
\left(1+\frac6{11}-\frac6{121}+\frac{91}{12\cdot1331}\right)\\
&=\frac{23983}{22308}
=\frac{43}{40}+\frac{19}{223080}.
\end{aligned}
$$

This proves the theorem.

## 6. Correspondence with Lean

[Cube.cube_bound and Cube.cube_eventual](lean/CubeBound.lean) state the lower bound and its version with $\varepsilon$. The first uses 00sodj’s maximum over admissible subsets of the integer cube. The second asserts the existence of a set for each sufficiently large side length. Both use real collinearity. See the [build instructions](lean/README.md) for the complete sources. [Combine.lean](lean/Combine.lean.in) joins the two cases for the lift lists. [Normal.lean](lean/Normal.lean.in), [Bonus.lean](lean/Bonus.lean), and [QuarterGain.lean](lean/QuarterGain.lean) handle the unchanged lists, the extra lifts, and the gain from the boxes.

[Patch.lean](lean/Patch.lean.in) orients the chain in the triangle with a leaf by looking directly at the sign of the inactive coordinate at the reflected residue. This agrees with Section 3 because $P_k-P_i$ has the opposite sign to $P_i$ when both are small and their difference is large.

[Volumes.lean](lean/Volumes.lean) uses a discrete lower bound for the chains. With $h$ a positive integer small relative to $r$, put $s=\lfloor(r-4h)/2\rfloor$. For each index $a\in\lbrace 0,\ldots,2s-1\rbrace$ the two possible coordinate values are

$$
a-r+h,\qquad a+r-h-2s.
$$

The first is negative and the second positive. Choose an index for each coordinate and then choose the signs. Whenever a positive value has an index at least as large as that of a negative value, the difference is at least $2r-2h-2s\ge r+2h$. After any shift in $\lbrace 0,\ldots,h-1\rbrace^3$ all coordinates remain small and a large difference persists. At most four of the eight sign choices can fail the index test. Indeed, after sorting by increasing index, all positive signs would have to precede all negative signs, with only four possible cuts. Distinct successful choices give distinct points, hence at least $4(2s)^3$ points before averaging over shifts. The boxes supply another $2s^3$. These bounds give the same leading terms as the volumes when $h/p\to0$.

[Limit.lean](lean/Limit.lean.in) takes a prime in a short relative interval with the same upper endpoint $11(n-1)/13$. Any prime in the prescribed interval suffices.
