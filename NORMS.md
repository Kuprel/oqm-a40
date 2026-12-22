# Two necessary conditions for magic-state codes

The [threshold question](https://openquantumproblems.com/p/A40) asks whether
a stabilizer protocol can distill T-type states past the five-qubit threshold.
An integer weight distribution can predict a better threshold even if no
code has those weights. Two tests rule out all ten lists in Appendix B of Kalra and Prakash.

## The norm condition

Let $C$ be a linear code of dimension $m$ over $\mathbb F_4$, of length
$n=2m+1$, with $\sum_i x_i^2 y_i=0$ for all $x,y\in C$. Taking $x=y$
shows that the weight of every word is even. Write $A_w$ for the number of
words of weight $w$, including the zero word. Define

```math
S=\sum_{j=0}^m (-1)^j 3^{m-j} A_{2j},\qquad
Q(a,b)=a^2-ab+b^2.
```

The [norm theorem](A40/SpectrumNorm.lean) proves the following alternatives.

| $m\bmod 3$ | Necessary value of $S$ for some integers $a,b$ |
|---|---|
| 0 | $Q(a,b)$ |
| 1 | $0$ |
| 2 | $2Q(a,b)$ |

## Seven exclusions by the norm condition

For the proposed distributions in [Kalra and Prakash, Appendix B](https://arxiv.org/pdf/2501.10163v3#page=44),
the [checked coefficient lists and exclusions](A40/CandidateSpectra.lean) give the following tests.
The last column is the exponent of the indicated prime in the number
required to be a norm. In the last case of the theorem we test $2S$ since
$4Q(a,b)=Q(2a,2b)$.

| Equation | Length | $S$ | Norm required | Obstruction |
|---|---:|---:|---|---|
| B.1 | 19 | 294,912 | $S$ | $v_2=15$ |
| B.2 | 23 | 15,925,248 | $2S$ | $v_2=17$ |
| B.3 | 29 | 1,358,954,496 | $2S$ | $v_2=25$ |
| B.5 | 35 | 125,023,813,632 | $2S$ | $v_2=27$ |
| B.6 | 25 | 106,168,320 | $S$ | $v_5=1$ |
| B.8 | 31 | 2,038,431,744 | $S$ | $v_2=23$ |
| B.10 | 31 | 60,133,736,448 | $S$ | $v_{59}=1$ |

For $p=2,5,59$, the polynomial $z^2-z+1$ has no root modulo $p$.
If $p$ divides $Q(a,b)$, then $p$ divides both $a$ and $b$, since
otherwise $a/b$ would be a root or $b=0$ modulo $p$ would force $a=0$
there too. Dividing both coordinates by $p$ removes a factor of $p^2$.
Thus none of the seven odd exponents is possible.

## The triple inequality

Let $B=A_4$, $L=A_6$ and assume $A_2=0$. Define the signed diagonal sums

```math
Q_r=\sum_{j=0}^m A_{2j}(-3)^j3^{n-2j}
\sum_{k=0}^r(-1)^k\binom{2j}{k}\binom{n-2j}{r-k}.
```

In particular $Q_0=3^{m+1}S$. If $`Q_0\gt 0`$, the
[triple inequality](A40/TripleInequality.lean) gives

```math
2(5L+4B)^2 Q_0 \le (180L+12LB+144B)Q_3.
```

The remaining three lists violate this inequality. Lean checks the
cross-multiplied integers, including the close case B.7.

| Equation | Length | $B$ | $L$ | Listed $Q_3/Q_0$ | Required minimum |
|---|---:|---:|---:|---:|---:|
| B.4 | 35 | 0 | 2,988 | 1 | 830 |
| B.7 | 25 | 21 | 759 | 90 | $557283/6128$ |
| B.9 | 31 | 0 | 369 | 48 | $205/2$ |

Together, the two tests exclude all ten displayed distributions B.1–B.10
in the cited version of the paper. The paper already discusses the
nonexistence of B.1, and B.5 has a reported threshold below the five-qubit
value. The result leaves other distributions at these lengths and the
unrestricted stabilizer question open.

## Proof of the triple inequality

Use the same $f,g,\chi$ as in the norm proof below. For a letter $a$ put

```math
M_a=\begin{pmatrix} f(a)&2g(a)\\-\overline{g(a)}&\overline{f(a)}\end{pmatrix},
\qquad P=\sum_{x\in C}\bigotimes_i M_{x_i}.
```

Index the rows and columns by subsets of the coordinates and give the
basis vector at $T$ squared length $2^{|T|}$. The
[local multiplication and adjoint identities](A40/QuaternaryTable.lean)
give $P^2=3^n |C|P$ and self-adjointness in this inner product.
Thus $P$ is a positive multiple of a projection.
The [weight-$`r`$ diagonal sum](A40/CodeDiagonals.lean) of $P$ is $Q_r$.
With $p_T=P_{T,\varnothing}$ we have $p_\varnothing=Q_0$ and

```math
8\sum_{|T|=3}|p_T|^2\le Q_0 Q_3.
```

Multiplying every codeword by $\alpha$ fixes the sum defining $P$.
The resulting phase shows $p_T=0$ unless $3$ divides $|T|$.
Write $\chi_T(x)=\prod_{i\in T}\chi(x_i)$ and
$R_x=\sum_{|T|=3}\chi_T(x)p_T$. For $x\in C$ the tensor for $x$ acts by
$3^n$ on $p$. Reading its empty and support rows gives
[the short-word identities](A40/ShortWords.lean). In weight four the
first row gives $Q_0+8R_x=9Q_0$. In weight six let
$X=\chi_{\operatorname{supp}x}(x)p_{\operatorname{supp}x}$. Then

```math
Q_0+8R_x+64X=-27Q_0,\qquad Q_0-R_x+X=-27X.
```

Consequently $R_x=Q_0$ in weight four and $2R_x=-5Q_0$ in weight six.
For $V_w(T)=\sum_{x\in C,\ \mathrm{wt}(x)=w}\chi_T(x)$ this gives

```math
2\sum_{|T|=3}(V_6(T)-2V_4(T))p_T=-(5L+4B)Q_0.
```

To bound $\sum_T |V_w(T)|^2$, group the nonzero restrictions on each
triple by their character. Different phases have negative real cross
terms and each phase occurs on nine patterns. Cauchy–Schwarz bounds
this sum by [nine times the collision count](A40/TripleRestrictions.lean),
where a collision is an ordered pair of words agreeing on a triple
of nonzero letters.

* In weight four distinct words cannot collide. Their difference would
  have weight at most two. This gives $\sum_T|V_4(T)|^2\le 36B$.
* In weight six the diagonal pairs give $20L$ collisions. For a distinct
  pair $x,y$ the difference $b=x+y$ has weight at most six. Equality
  would mean exactly three common sites with identical letters, violating
  orthogonality. Thus $b$ has weight four.
* For fixed $x$ and $b$ write $k$ for the size of the support intersection.
  A translate of weight six requires $k\ge 2$. When $k=2$ both common
  letters must cancel, so [at most one rotation](A40/RotationCount.lean)
  of $b$ works and gives four collisions. When $k=3$ each rotation gives
  at most one. When $k=4$ there are none.

Let $J$ count ordered pairs $(x,b)$ of weights six and four with $k=4$.
Averaging over the three rotations gives
$\sum_T |V_6(T)|^2\le 180L+12(LB-J)$.
In the [cross term](A40/TriplePairing.lean) a pair with $k=3$ contributes
positively, since the three nonzero ratios sum to zero and multiply to
one. For $k=4$ there are four triples, each contributing at least $-1$
to twice the real part. This proves the [combined estimate](A40/OverlapEstimate.lean)

```math
\sum_T |V_6(T)-2V_4(T)|^2
\le 180L+12LB+144B-4J\le 180L+12LB+144B.
```

Cauchy–Schwarz applied to the sum against $p_T$ now gives the claim.

## Proof of the norm theorem

Use the [four-letter alphabet](A40/FourLetters.lean) with $\alpha^2=\alpha+1$
over $\mathbb F_2$. In the Eisenstein integers let $\zeta^2+\zeta+1=0$ and
$\delta=1+2\zeta$, so $\delta^2=-3$. Define three functions on the letters.

* $f(0)=3$ and $f(x)=\delta$ for $x\ne0$.
* $\chi(0)=0$ and $\chi(\alpha^r)=\zeta^r$. Set $g=f\chi$.
* $\epsilon(a+b\alpha)=(-1)^a$ for $a,b\in\mathbb F_2$.

Write $[x,y]=f(x)g(y)-g(x)f(y)$ and

```math
H(x,u,y)=\epsilon(x^2u+(x+u)^2y+y^3)\, f(x+u+y).
```

The [two local identities](A40/PairKernel.lean) are finite calculations
in the Eisenstein integers. Lean checks them by reduction.

```math
\begin{aligned}
3H(x,0,y)&=f(x)\overline{f(y)}+2g(x)\overline{g(y)},\\
9\sum_{u\in\mathbb F_4}H(a,u,b)H(c,u,d)&=4[a,c]\overline{[b,d]}.
\end{aligned}
```

Pair $2m$ coordinates arbitrarily and call the remaining coordinate $`*`$.
Let $`D`$ consist of words constant on each pair and zero at $`*`$. Write
$d=\dim(C\cap D)$. Sum $\prod_i H(x_i,u_i,y_i)$ over $x,y\in C$ and $u\in D$.

**First sum over the code.** For $u\in C$ every sign is positive after
multiplying over the coordinates. The sum over $x,y$ is then
$4^m\sum_{x\in C}\prod_i f(x_i)=4^m3^{m+1}S$.
For $u\notin C$, there is a $c\in C$ with $\sum_i u_i^2 c_i=\alpha$.
Indeed, $u$ is isotropic. If orthogonal to $C$, adjoining it would violate
the [dimension bound](A40/HermitianDimension.lean). Scale a word with nonzero
pairing to obtain $c$. Simultaneously translating $x,y$ by $c$ preserves
$x+u+y$ and contributes the sign $\epsilon(\alpha+\alpha^2)=-1$.
This [cancels the entire sum](A40/CodeContraction.lean) for that $u$.

**First sum over the pairs.** Put $B(x)=\prod_{(i,j)}[x_i,x_j]$ over the
chosen pairs, $`V=\sum_{x\in C} f(x_*) B(x)`$ and
$`W=\sum_{x\in C} g(x_*) B(x)`$. The two local identities and the preceding
calculation give the [exact identity](A40/PairingNorm.lean)

```math
4^d 3^{3m+2} S=V\overline V+2W\overline W.
```

Multiplication of all codewords by $\alpha$ permutes $C$ and gives
$V=\zeta^m V$ and $W=\zeta^{m+1} W$. At least one term vanishes.
When both vanish $S=0$. For the other two cases, the factors of four
can be removed by the argument at $p=2$ above. Factors of three can
also be removed. If $3$ divides $Q(a,b)$ then $a+b=3k$ and
$Q(a,b)=3Q(b-k,b-2k)$. In the case $V=0$ this first shows that $2S$
is a norm. Both coordinates are then even, giving $S=2Q(a,b)$ for
some integers $a,b$.
