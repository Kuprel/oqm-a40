# Can a Clifford branch beat the five-qubit magic-state threshold?

**The unrestricted question remains open here.** The exact finite search excludes a winning branch on **one through eleven inputs**, subject to the published graph classification and the computation below. The search checks all input orientations, all output choices, and postselection signs. It does not impose cyclic symmetry, a CSS form or a transversal gate.

**Earlier work.** Denis Titov obtained the exclusion through eleven inputs first, with a similar search over the same graph classification ([nine inputs](https://github.com/OpenRSI-Foundation/physics-commons/issues/270) and [eleven inputs](https://github.com/OpenRSI-Foundation/physics-commons/issues/274), 6 December 2026). The search here is a separate confirmation. For $M_3$ codes, [Kalra and Prakash](https://arxiv.org/abs/2501.10163) searched fewer than 20 inputs, and [Hernandez](https://github.com/OpenRSI-Foundation/physics-commons/issues/534) covers at most 19 inputs and the distance-eight codes behind 21 inputs. Adib Mahmud [excluded eight of the ten Appendix B lists first](https://github.com/jpbruneton/open_quantum_problems/issues/73).

The [Lean target](A40/Target.lean) asks for strict gain with nonzero success probability. Set $s=\sqrt 7$, $t=1/s$, $A=X+Y+Z$, and $\rho=(I+tA)/2$. For the unnormalized remaining qubit $\sigma$, the requested inequality is

```math
s\,\mathrm{tr}(A\sigma)>3\,\mathrm{tr}\,\sigma.
```

The input itself attains equality. The [five-qubit threshold question](https://openquantumproblems.com/p/A40) motivates this one-output test. See also [Rall on signed enumerators](https://arxiv.org/abs/1702.06990) and [Kalra and Prakash on linear codes](https://arxiv.org/abs/2501.10163).

## An interval bound for one-output $M_3$ codes, through 27 inputs

For every one-output $M_3$ code with at most 27 inputs, every invariant
codespace and identical T-axis inputs with $7t^2\le 1$, each absolute logical
Bloch coordinate is at most $|t|$. This rules out a higher threshold for
iterations of these projections on identical T-axis copies. The unrestricted
Clifford search below has a different scope.

| Inputs | Write-up | Certificates, replayed exactly |
| ---: | --- | --- |
| up to 23 | [research/README.md](research/README.md) | 151 systems, `./research/verify.sh` |
| 25 | [bound25/README.md](bound25/README.md) | 139 systems |
| 27 | [bound27/README.md](bound27/README.md) | 338 systems, with case trees |

[lean27](lean27/README.md) proves in Lean, with only the three standard
axioms, that every Hermitian self-dual code over $\mathbb F_4$ of length at
most 28 satisfies $|B(t)|\le 3A(t)$ for $7t^2\le1$, with any site as root. This
covers all three sizes: the component classification, the linear systems,
their certificates and the case trees are all inside the Lean proof. Since
24 December the reduction from the qubit statement to self-dual codes (Section 1
of the [23-input write-up](research/README.md)) is in Lean too:
`Bound27.Qubit.m3_bound` states the bound for $[[n,1]]$ qubit codes with
$n\le27$, postselection and Clifford decoding, with every notion defined by
complex matrices, and derives it from the self-dual statement.

## Two restrictions on linear codes

The [Eisenstein norm condition](NORMS.md) holds for every Hermitian
self-orthogonal quaternary code of length $2m+1$ and dimension $m$.
Combining it with a bound on the overlaps of short words, Lean
[rules out all ten displayed weight distributions](A40/CandidateSpectra.lean)
in [Appendix B of Kalra and Prakash](https://arxiv.org/pdf/2501.10163v3#page=44). These include the highlighted 23-
and 29-input examples. These two restrictions concern the listed
distributions. The interval bound above also handles every other
distribution for the stated protocol through 27 inputs.

## Checks and scope

| Inputs | Connected graph classes | Quartets checked | Ties | Strict gains |
|---:|---:|---:|---:|---:|
| 1 | 1 | 4 | 2 | 0 |
| 2 | 1 | 24 | 0 | 0 |
| 3 | 2 | 256 | 0 | 0 |
| 4 | 4 | 2,560 | 0 | 0 |
| 5 | 11 | 33,792 | 6 | 0 |
| 6 | 26 | 372,736 | 0 | 0 |
| 7 | 101 | 6,619,136 | 0 | 0 |
| 8 | 440 | 129,761,280 | 0 | 0 |
| 9 | 3,132 | 4,105,175,040 | 10 | 0 |
| 10 | 40,457 | 233,322,315,776 | 0 | 0 |
| 11 | 1,274,068 | 32,062,971,052,032 | 0 | 0 |

A quartet groups four choices of signs at the output. Counts include symmetries and do not count distinct circuits. Disconnected spectators can give extra ties. Through eleven inputs the totals are **1,318,243** representatives and **32,300,535,332,636** quartets. All the stronger convex-hull tests passed too.

* [Magic.lean](A40/Magic.lean) proves the signed Pauli expansion for the actual postselection matrix. [IntegerTest.lean](A40/IntegerTest.lean) proves `A40.integer_criterion`, an equivalence to the original statement in any size. It requires the signed action of an actual Clifford unitary. Arbitrary signed tables are insufficient.
* [Hull.lean](A40/Hull.lean) proves the numerical comparison for an aligned quartet, the convex decomposition and the early rejection inequality. [Parity.lean](A40/Parity.lean) checks the three-input reduction in symmetrized coordinates. [Parity details](PARITY.md) give the matrix argument.
* The graph reduction below, catalogue coverage, and [C++ enumeration](scan.cpp) are **outside Lean**. [crosscheck.py](crosscheck.py) uses the computational-basis matrices directly for all classes through five inputs. [parity_check.py](parity_check.py) checks both three-input matrix identities entry by entry. [output_check.py](output_check.py) handles a parity word containing the output, and [four_check.py](four_check.py) verifies the 32 cases with two checks on the same four sites. The saved [logs](results/) and [count check](totals.py) record finite results. No step extrapolates a finite search to arbitrary size.

## Signed Pauli test

Write $n=m+1$ and conjugate each input Pauli word $P$ by the decoder. The last $m$ factors must be I or Z for its all-zero block to survive. In the surviving terms, let $C_0(P)$ be the sign when the first factor is I, and $C_1(P)$ the sign when it is X, Y or Z. All other coefficients are zero. The two tallies

```math
T_j=\sum_P s^{n-\mathrm{wt}(P)}C_j(P)
```

equal $2^m s^n$ times the success trace and the axis trace, respectively. This follows from Pauli orthogonality and the input moment $t^{\mathrm{wt}(P)}$. A win is equivalent to $`T_0\gt 0`$ and $`sT_1-3T_0\gt 0`$. Both signs are decidable over integer pairs representing $a+b\sqrt7$.

## Why a graph search suffices

Apply the decoder to one half of each of $n$ Bell pairs and postselect the specified $n-1$ zeros. The remaining vector on $N=n+1$ sites is a stabilizer state up to a scalar. In indices it is proportional to
$\sum_{i,x} U_{(i,0,\ldots,0),x}|i\rangle|x\rangle$.
Contracting the input sites with $\rho^T$ returns a positive multiple of the desired output. The transpose reverses one Bloch sign and is included in the search.

Every pure qubit stabilizer state is local-Clifford equivalent to a graph state by [Van den Nest, Dehaene and De Moor, Theorem 1](https://arxiv.org/abs/quant-ph/0308151). Graph local complementation and relabelling are accounted for by the [Danielsen database](https://www.codetables.de/larsed/vncorbits/) and [classification through 12 vertices](https://arxiv.org/abs/math/0504522). Local Cliffords permute and sign the three axes. The orbit of $(t,t,t)$ consists of all eight sign choices, since the parity of the permutation can compensate the signs. The same observation applies to the readout. An input-only connected component contributes only a positive factor because the inputs have full rank. An isolated output is a stabilizer state, with axis sum at most one. Thus it suffices to test each connected representative with every site as possible output.

For a binary symmetric zero-diagonal adjacency matrix $G$, multiply the graph generators indexed by a bit vector $x$. Set $z=Gx$ over the binary field and $`y=x\mathbin{\&}z`$. The label has weight $w=|x\lor z|$. Moving Z past X contributes the parity of the number $E(x)$ of induced edges. Replacing XZ by $-iY$ contributes $(-1)^{|y|/2}$, since $|y|$ is even. Choose the local signs of X, Z and Y as $(-1)^{p_i},(-1)^{q_i},(-1)^{p_i+q_i+h_i}$. The graph expectation of the product of the signed $sI+A$ operators is

```math
W_h(l)=\sum_x(-1)^{E(x)+|y|/2+h\cdot y+l\cdot x}s^{N-w},\qquad l=p+Gq.
```

All $l$ occur. Complementing every bit of $h$ gives the same values. The Walsh transform computes all $W_h(l)$ for one $h$. These numbers are strictly positive since $`s\gt \sqrt3`$.

## Root comparison and the stronger bound

At root $r$, flipping two signs shifts $l$ by $e_r$, $Ge_r$, or their sum. These are three distinct nonzero vectors for a connected graph of at least two vertices. Each coset gives a quartet. The other four signs occur when toggling $h_r$, up to the complement symmetry. Put $S=\sum W=4d$ for the quartet, $M=\max W$, $L=\min W$. The average $d$ removes the three nonidentity root contributions.

For fixed input orientations let $a,b,c$ be the absolute output Pauli moments, rescaled so the trace is $d$, with $c$ the smallest. In the quartet that contains the fully aligned orientation,

```math
s(M-d)=a+b+c,\qquad s(L-d)=c-a-b.
```

Consequently strict gain is exactly $`14M\gt 5S`$. The diagnostic labelled `near` reports the best strictly subthreshold score found above $M/S=0.35$, or zero when there was no such score. Its floating-point value never determines acceptance.

Let $H$ be the convex hull of the six Pauli eigenstates and the eight input orientations. In the sorted octant the condition $a+b+(s-2)c\le d$ suffices for membership. Use masses $sc,a-c,b-c,d-a-b-(s-2)c$ for the aligned cube corner, the first and second axes, and the maximally mixed state. Necessity follows by testing the vertices. For the aligned quartet the sign of the facet violation is the sign of

```math
14(M+L)-8S-2s(M+3L-S).
```

Testing both quartet parities is safe. The nonaligned maximum corresponds to subtracting twice the smallest component from the aligned axis sum. Its range $M-L$ is unchanged, so its facet expression cannot be larger.

This bound also applies to trees of one-output stabilizer operations of arity at most eleven, with independent leaves in $H$. Expand the inputs as mixtures of vertices. Contract each stabilizer input in the branch vector first. The resulting vector is zero or proportional to another stabilizer state with fewer legs. The graph calculation covers the other inputs. Linearity before normalization preserves the cone over $H$, so the argument iterates. This does not cover a general circuit with an entangled intermediate register.

## Integer safety and reproduction

Each signed sum and each Walsh intermediate has absolute coefficient bound $|a|+s|b|\le(1+s)^N$, since $w\ge |x|$. This is below 5,520,000 for $N\le12$. The comparison expressions fit signed 32-bit components and squared comparisons fit signed 64-bit integers. The early filter uses $`10M\lt 3S`$, sufficient by `Hull.prefilter`. For $N\le11$ it approximates $48W$ by $48a+127b$, with error below 2300 per entry. Its slack 51,000 exceeds 22 times that error. For $N=12$ it uses $31a+82b$ with error at most $0.019\sum_x |b_x|$ rounded up. The factor 22 covers both sides of the test. Uncertain cases always use exact comparisons.

The optional vectorized [batch test](batch.h) first approximates $17W$ by $17a+45b$ on four or eight independent orientations. The rounding allowance is $32(1+\lfloor 23\sum_x |b_x|/1000\rfloor)$. In [Screen.lean](A40/Screen.lean), Lean checks the error constant and proves that $`13M-3L\lt 4S`$ with that slack suffices even if the extrema change after rounding. Each approximate Walsh entry has magnitude below 94 million. The comparison uses at most 16 such terms per side plus the allowance, which fits in a signed 32-bit integer. The test discards an orientation only when every quartet passes. The diagnostic `sampledNear` therefore omits some subthreshold scores.

With Elan and Python 3 installed, run from this directory.

```sh
lake exe cache get
./verify.sh
```

The project pins Lean and Mathlib 4.33.0. The [Lean check](check-lean.sh) builds the local [target](A40/Target.lean), all reductions and screening lemmas. It checks [40 named axiom reports](ProofAudit.lean), audits all project declarations and replays every library module. The verifier also checks the totals in the saved scan logs.

To repeat the full graph enumeration, run `./verify-scan.sh` with GCC or Clang supporting C++17, Python, NumPy, curl, shasum and gzip. It downloads the graph6 files into `.lake/reps`, checks their hashes, and scans sequentially. To verify only saved counts use `python3 totals.py`. The saved eleven-vertex run used two shards for minimum weight at least three and three shards for minimum weight at most two. Each set partitioned the catalogue by line number modulo its shard count. A sequential run combines the five lines into one.

The [saved twelve-vertex run](results/12.log) partitions the 1,274,068 rows by minimum stabilizer weight. There are 1,078,549 rows of weight two or three, 195,455 of weight four, and 64 of weight at least five. The low-weight scan used the full file with the `-3` filter. The middle scan used the weight-four list from `FOUR_LIST=1` and `--count-four` without its final summary line. Both used chunks of 512 rows with a shorter final chunk. The last scan used the full file with the `5` filter. The saved totals combine the chunks in each group. The sequential verification scans every row once without these filters.

The first unexcluded size is twelve inputs. The all-size question requires either a concrete successful Clifford branch or a bound valid for arbitrary connected stabilizer states.

## AI use

Brett Kuprel directed the project. The arguments, software, Lean proofs and notes were produced with AI coding assistants. The project files do not record which assistant wrote which part. Anthropic Claude reran the checks in December 2026 and added the note on earlier work.
