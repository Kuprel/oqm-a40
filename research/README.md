# A bound for one-output $M_3$ distillation through 23 inputs

**Update, 23 December 2026.** The same bound holds through 27 inputs ([25 inputs](../bound25/README.md), [27 inputs](../bound27/README.md)). Everything from Section 2 on, for self-dual codes and including the integer certificates, is now proved in Lean in [lean27](../lean27/README.md), for every length up to 28. Section 1, the reduction from the qubit statement to self-dual codes, is in Lean too since 24 December: `Bound27.Qubit.m3_bound` proves the theorem below, for every $n\le27$, from the definitions of stabilizer codes, postselection and Clifford decoding.

**Proposed computer-assisted theorem.** Take any $[[n,1]]$ qubit stabilizer code with $n\le 23$ whose signed stabilizer group is invariant under simultaneous cyclic permutation $X\to Y\to Z\to X$. Postselect on its codespace and decode by a Clifford. On identical independent inputs

```math
\rho_t=\tfrac12(I+t(X+Y+Z)),\qquad 7t^2\le 1,
```

each of the three absolute output Bloch coordinates is at most $|t|$. This includes degenerate codes. There is no minimum distance hypothesis.

In particular at $t=1/\sqrt7$ the strict gain in the [local A40 target](../A40/Target.lean) is impossible for this class. The stronger interval statement also covers iteration with identical T-axis copies at every round. Logical Clifford corrections and twirling cannot increase the largest absolute coordinate. Starting at the five-qubit threshold $\epsilon_5=(7-\sqrt{21})/14$, no sequence of these rounds can converge to the pure T state. The five-qubit code attains equality at the threshold.

This leaves [A40](https://openquantumproblems.com/p/A40) open for larger codes and general stabilizer protocols. The statement assumes the invariant codespace in each round. It does not allow arbitrary choices of syndrome or independently changing the input orientations.

## Verification

From the A40 project directory, with its pinned Lean and Mathlib dependencies in place, run

```sh
./research/verify.sh
```

The [integer checker](check_bounds.py) needs only Python 3.9 or newer. It checks **1,464 cases, 151 systems, 3,056 identities and 97,108 coefficient comparisons**. The cases describe possible block sizes, including some that may be impossible. They are not a count of codes. The [local tests](test_blocks.py) separately enumerate small cosets, invert the character sums for the paired blocks, count the cases and check the five-qubit equality.

[Interval.lean](Interval.lean) proves the implication from nonnegative coefficients to the bound on the normalized output. The code classification, physical interpretation and construction of the linear inequalities are mathematical arguments below. Their use of finite integer certificates is outside Lean. This result is separate from the existing [Lean exclusions of ten proposed distributions](../NORMS.md) and the [general Clifford scan](../README.md).

## 1. The output coordinate

Use the Hermitian inner product $\langle u,v\rangle=\sum_i u_i^2v_i$ on $\mathbb F_4$. Write $\omega^2=\omega+1$ and label $I,X,Y,Z$ by $0,1,\omega,\omega^2$. Write $P(x)$ for the unsigned Pauli tensor. The code correspondence and signed weight rule are in [Kalra and Prakash, Sections 2.4 and 3](https://arxiv.org/pdf/2501.10163v3) and [Rall](https://arxiv.org/abs/1702.06990). We include the reduction to fix the signs.

The stabilizer labels form an additive code closed under multiplication by $\omega$, hence a linear code $C$. Commutation with all scalar multiples gives Hermitian orthogonality by nondegeneracy of the field trace pairing. Its size is $2^{n-1}$, so $n=2m+1$ and $\dim C=m$. All words have even weight. The three cyclic shifts of a label have the same stabilizer sign. Multiplying the first two unsigned tensors gives $i^{\mathrm{wt}(x)}$ times the third. The sign is therefore $(-1)^{\mathrm{wt}(x)/2}$.

Extend $C$ by a distinguished coordinate (*root*). In $C^\perp/C$ choose a nonzero class $v+C$. Its norm is one since this one-dimensional Hermitian quotient is nondegenerate. Then

```math
D=\{(a,av+c):a\in\mathbb F_4,\ c\in C\}
```

is self-dual of length $N=n+1$. The tensors $g(x)=(-1)^{\mathrm{wt}(x)/2}P(x)$ for $x\in D$ form a stabilizer group. Indeed if the ratios of letters on the common nonzero support are $1,\omega,\omega^2$ with counts $a,b,c$, orthogonality makes the three counts equal modulo two. The Pauli product phase is $i^{b-c}$ and the sign correction contributes $i^{2a+b+c}$. Their product is one. In particular $2^{-N}\sum_{x\in D}g(x)$ is a positive rank-one projector.

Let $A_j$ count words of $D$ with zero root and total weight $2j$. Let $B_j$ count those with nonzero root and total weight $2j+2$. Thus $B_j$ counts all logical words of **input** weight $2j+1$, over the three nonzero cosets. Put

```math
A(t)=\sum_{j=0}^m A_j(-t^2)^j,\qquad B(t)=\sum_{j=0}^m B_j(-t^2)^j.
```

The success probability is $`A(t)/|C|\gt 0`$ because the input is full rank. For a fixed nonzero root label, remove the root Pauli from the corresponding $g(x)$, retaining the sign. The remaining tensors act as the same logical observable on the codespace, since their pairwise products belong to the stabilizer. Different nonzero root labels give anticommuting logical observables. Each label receives precisely $B_j/3$ words of that weight by scalar multiplication. Their sign is $(-1)^{j+1}$. Expanding the codespace projector in each logical expectation therefore gives the common absolute coordinate

```math
\left|\frac{t B(t)}{3 A(t)}\right|.
```

For the five-qubit code, $A(t)=1+15t^4$ and $B(t)=-30t^2+18t^4$. Substitution gives the absolute value of [the existing five-qubit map](../A40/FiveMap.lean).

## 2. A finite test on a continuous interval

Set $x=7t^2$. For each sign $`s\in\{1,-1\}`$ we prove nonnegativity of

```math
7^m(3A(t)+sB(t))=\sum_{j=0}^m p_jx^j,\qquad
p_j=(-1)^j7^{m-j}(3A_j+sB_j).
```

Multiply each summand by $(x+(1-x))^{m-j}$. The coefficient of $x^k(1-x)^{m-k}$ is

```math
L_{s,k}=\sum_{j=0}^k \binom{m-j}{k-j}p_j.
```

We certify $L_{s,k}\ge0$ separately for every $k$ and sign. All basis functions are nonnegative on $[0,1]$. It follows that $|B(t)|\le 3A(t)$ on the whole interval. The proof in [Interval.lean](Interval.lean) uses this unnormalized Bernstein basis.

## 3. The weight-four components

A self-dual subcode on a subset of sites splits as a direct summand. The projection of $D$ on those sites is orthogonal to that subcode and therefore belongs to it. Subtract this projection to separate the two summands. A direct summand away from the root multiplies both logical numerator and denominator by the same positive quantity. It suffices to bound the factor containing the root.

A weight-two word generates a self-dual pair, so we can remove such factors first. For $N\le10$ the certificates use only the resulting minimum weight four, except for the pair itself. In larger lengths we may also remove any self-dual factors on six or eight sites. Each removal reduces the length, and every smaller odd input count is checked.

Call a one-dimensional span of weight-four words a *tetrad*. In a code of minimum weight at least four, two distinct tetrads cannot have identical support. A scalar multiple would cancel at least one coordinate, producing a nonzero word of smaller weight. Intersections of size one violate orthogonality. Join tetrads when their supports intersect. Up to permuting sites and multiplying individual coordinates by nonzero scalars, every remaining connected component generates one of the following subcodes.

| Block | Subcode on the block | Tetrads |
|---|---|---:|
| $D_{2k}$, $k\ge2$ | $(x_1,x_1,\ldots,x_k,x_k)$ with $\sum x_i=0$ | $\binom{k}{2}$ |
| $E_5$ | Rows $(1,1,1,1,0)$ and $(0,1,\omega,\omega^2,1)$ | 5 |
| $E_7$ | Generator columns are the seven nonzero binary triples | 7 |

**Three common sites.** The three nonzero ratios sum to zero, hence they are all different. The two words normalize to the $E_5$ rows. Any two columns are independent, so its dual has minimum weight at least three. An additional tetrad meeting this block and using an outside site must use exactly three inside and one outside. This gives a self-orthogonal subcode of dimension three on six sites, a self-dual factor. An entirely internal additional word cannot increase the dimension on five sites. Every nonzero word in $E_5$ has weight four.

**Two common sites.** The two ratios must agree. Scale the words and coordinates so they generate $D_6$ on three pairs. An isolated tetrad is $D_4$. Otherwise choose a maximal such paired subcode in the component. For every other tetrad meeting it, the parities of its intersection sizes with the pairs all agree. Indeed each union of two pairs is an existing tetrad, and intersections of size one or three have been excluded in this case.

If the parities are even, the word either uses two whole pairs, an existing tetrad, or one whole pair and two outside sites. In the latter case the entries on the pair are equal by orthogonality with a two-pair generator. The outside sites can be scaled to extend the paired subcode, contradicting maximality.

If the parities are odd, the word uses one site from each pair, so $k=3$ or $4$. All entries on these sites agree by the same orthogonality test. For $k=4$ this gives a self-dual factor on eight sites. For $k=3$ the fourth site is new. Scale all the entries of this word to one. Using two generating pair unions as the first two rows and the new word as the third gives exactly the seven nonzero binary columns of $E_7$. Its dual has minimum weight at least three. Thus a tetrad extending the block would give a self-dual factor on eight sites. The seven nonzero binary combinations and their scalar multiples give 21 words of weight four. The 42 remaining nonzero combinations use two independent binary rows as the two field components and have weight six. This completes the list.

The argument classifies only the subcode generated by tetrads. Higher-weight words may couple different blocks arbitrarily.

## 4. From component sizes to the columns of a linear system

For $N\ge12$, record the component containing the root, or `s1` if the root lies in no tetrad. The remaining components form an unordered multiset of the three types above. Any remaining sites are singletons. [coverage.py](coverage.py) generates every multiset that fits in $N$ sites. We can mark only some components in a proof, leaving the other sites in a single group. This allows one certificate to cover many multisets.

Fix the marked blocks, including the root block. On each marked component let $U$ be its tetrad-generated subcode. A singleton has $U=0$. The projection of any word of $D$ belongs to $U^\perp$. Translating by the direct sum of the marked subcodes partitions $D$ into cosets. Each coset contributes a product of local weight counts, with the remaining unmarked word fixed. We always track the root separately, so the weight of the first block excludes the root bit. The variables are the nonnegative numbers of cosets of each resulting type. There is no assumption that the types occur equally often.

The [local profiles](split_bounds.py) can be reconstructed as follows.

* On $D_{2k}$, orthogonality says the sum in every pair is a common $d$. Write the pairs as $(x_i,x_i+d)$. Each coset is specified by $d$ and $h=\sum x_i$. Scalar multiplication reduces $d$ to zero or one. Count all choices of the $x_i$ for each $h$ by keeping their running sum, the weight and the root indicator. Pair permutations and pair swaps act transitively on the sites.
* On $E_5$ and $E_7$, the zero coset has the counts in Section 3. The sites are transitive. For $E_5$ the five columns are all projective points of a line over $\mathbb F_4$, and for $E_7$ binary invertible matrices permute the columns transitively. Thus the fraction of weight-$`w`$ words meeting the root is $w/|S|$ on a block $S$. The quotient $U^\perp/U$ is one-dimensional. Scalar multiplication permutes its three nonzero cosets transitively. Subtract the zero coset from the split dual enumerator, computed by the transform below with divisor $|U|$, then divide by three.
* `r8`, `r16` and `r20` combine two, four or five non-root $D_4$ components into a single weight group. Multiply their local enumerators, allowing all multisets of the three $D_4$ profiles. These are $1+3z^4$, $2z^2+2z^4$ and $4z^3$.
* On the remaining sites only the total weight is recorded. One fixed word of weight $`w`$ contributes the monomial $z^w$.

**Permitted columns.** The least weight in a product column is the sum of the local minima. Drop any column of odd parity or positive minimum smaller than the case requires. For a tetrad decomposition, every weight-four word intersecting a marked component lies in the marked subcode and is zero elsewhere. A coset with least weight four must therefore have zero local coset on every marked component. It can have four occupied sites in the unmarked remainder. If the remaining components contain at most $h$ tetrads, the count of these last cosets is at most $3h$ times the count of the column containing the all-zero word, which is one. This is the optional cap in the checker. The cap never limits higher-weight words.

**The tetrad-free length 24 case.** If the minimum weight is at least eight, no further marking is needed. Otherwise choose a weight-six word, mark whether it contains the root, and scale its six nonzero letters to one. Here $U$ is the line spanned by this word, encoded by `w6`. A restriction orthogonal to it has four symbol counts $h_0,h_1,h_2,h_3$ of equal parity. Indeed the counts of the three nonzero letters have equal parity by the zero-sum condition, and the length is even. Translation by the four constants gives weights $6-h_i$. When the root is among these sites, exactly one translate is zero there. Its symbol count must be positive, and every possible such choice is included. This is a covering argument even when a code has several weight-six words.

## 5. Linear constraints and exact certificates

Let $F_w$ count words with physical weights $w=(w_1,\ldots,w_b)$ in the chosen groups of sizes $n_i$, including a separate group of size one for the root. Write $|w|=\sum w_i$ and

```math
K_j^{(q)}(u;n)=[z^j](1-z)^u(1+(q-1)z)^{n-u}.
```

Every $F_w$ is linear in the column variables of Section 4. Two transforms give the additional rows used in [bounds.json](bounds.json).

**M.** Self-duality gives the split MacWilliams equality

```math
\sum_w F_w\prod_i K^{(4)}_{j_i}(w_i;n_i) - 2^N F_j=0.
```

Indeed the sum of trace characters over $D$ at a vector $y$ is $|D|=2^N$ on the dual and zero otherwise. Summing over vectors of profile $j$, a nonzero test letter gives a local sum of three at a zero position and minus one at a nonzero position. This gives the displayed polynomial coefficient. The same argument for $U$ produces $|U|$ times its dual enumerator.

**T.** Evaluate the positive projector from Section 1 on products of pure T states with independent choices of signs $t_i=\pm1/\sqrt3$. Sum over choices having $j_i$ negative signs in each group, and multiply by $2^N3^{N/2}$. The result is

```math
\sum_w F_w(-1)^{|w|/2}3^{(N-|w|)/2}
\prod_i K^{(2)}_{j_i}(w_i;n_i)\ \ge\ 0.
```

Each nonzero letter contributes the sign at its own site. This explains the binary transform. Only a subset of these valid inequalities is used. The proof needs no assertion that the others vanish.

The use of split enumerators for this problem also appears in [Mahmud's exclusions of specific Appendix B polynomials](https://github.com/jpbruneton/open_quantum_problems/issues/73). Here the groups follow the component structure and the target inequalities cover every weight distribution in each case.

**Replay.** Each row in the JSON file contains $n$, the marked groups, a minimum-weight filter, the optional cap, and $2(m+1)$ proofs ordered by sign $+1,-1$ and then by increasing $k$. Filter 3 uses evenness to impose minimum four in small lengths without assuming a particular tetrad decomposition. Filter 4 uses the decomposition as well. Every proof gives a positive integer $d$ and a list of row names and integer multipliers satisfying

```math
d L_{s,k} = \sum_i \lambda_i R_i
```

as an identity in **every column**. An `M` multiplier may have either sign. The `T` inequalities, individual variable bounds `V` and optional cap `C` have positive multipliers whenever used. The checker also verifies that the marked groups exist in every case to which the certificate is applied, and that the unmarked tetrad count fits the cap. Every case must be covered.

| Inputs | Cases | Linear systems |
|---|---:|---:|
| 1, 3, 5, 7, 9 | 5 | 5 |
| 11 | 36 | 8 |
| 13 | 60 | 9 |
| 15 | 97 | 10 |
| 17 | 153 | 11 |
| 19 | 235 | 23 |
| 21 | 354 | 27 |
| 23 | 524 | 58 |

Together these identities imply Section 2, completing the bound within the stated class.

## Reproducing the search

The replay uses no numerical optimizer. To regenerate the certificates, [find_bounds.py](find_bounds.py) reads the group choices from [plans.json](plans.json). It uses numerical linear programming to choose candidate rows and then solves and checks the resulting identities over the rationals. The replay expands the physical tuples directly and computes the Krawtchouk coefficients by polynomial multiplication. The search instead uses factored transforms and binomial sums. Both share the local profiles, which [test_blocks.py](test_blocks.py) checks separately.

With `uv` installed, these commands run from the A40 directory. The output path must be new.

```sh
uv run --no-project --python 3.12 --with python-flint==0.9.0 --with numpy==2.5.5 --with scipy==1.18.1 python -B research/find_bounds.py .lake/regenerated.json
python3 -B -S research/check_bounds.py .lake/regenerated.json
```

## The first larger size

[frontier25.py](frontier25.py) checks a rational point of the 25-input relaxation with a selected weight-six word through the root. This is a test case for strengthening the inequalities.

* The aggregate counts are integers. Every positive-weight count is a multiple of three. All 252 split MacWilliams equalities and all 252 pure-state tests for this partition hold.
* The [norm and triple tests](../NORMS.md) hold. The norm is $S=39\cdot 4^{10}=Q(7168,2048)$. The ratio of the third and zeroth diagonal sums is $3307/52$, above the required $60$.
* The scaled endpoint margin $7^{12}(3A-B)$ is $-2{,}818{,}572{,}288$. Yet this particular split requires $38{,}736/265$ words of weight six disjoint from the marked support. That count must be integral in a code.

The [table](frontier25.json) gives the column numerators in the order generated by `System(25, ('w6',), 6)` with denominator 795. It shows why these linear constraints alone cannot prove the same bound for this partition. It supplies no protocol and says nothing conclusive about other possible splits of the aggregate counts.
