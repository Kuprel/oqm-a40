# The one-output $M_3$ bound at 25 inputs

22 December 2026. **A40 stays open.** This folder extends the [bound through 23 inputs](../research/README.md) by one size. Read that write-up first. Its Sections 1 to 5 are used here unchanged.

**Proposed computer-assisted theorem.** Take any $[[25,1]]$ qubit stabilizer code whose signed stabilizer group is invariant under the simultaneous cyclic permutation $X\to Y\to Z\to X$. Postselect on its codespace and decode by a Clifford. On identical independent inputs $\rho_t=\tfrac12(I+t(X+Y+Z))$ with $7t^2\le1$, each absolute output Bloch coordinate is at most $|t|$.

With the earlier result this gives the same statement for every odd $n\le25$. The scope is the same as before: one output, the invariant codespace in every round, identical T-axis inputs. It says nothing about general stabilizer protocols.

## Status of each part

| Part | How it is checked |
| --- | --- |
| Everything below for self-dual codes: every Hermitian self-dual code over $\mathbb F_4$ of length at most 28, with any root, has $3A(t)\pm B(t)\ge0$ when $7t^2\le1$ | [Lean](../lean27/README.md), theorem `Bound27.bound`, with only the standard axioms and no `native_decide`. Checked here on 23 December. It covers this size and every smaller one. |
| 3,614 linear identities in 139 systems, covering 761 layouts | [Exact replay](refine.py) with Python integers only. Passed here on 22 December ([log](replay25.log)). |
| Local coset profiles of every block type | [test_blocks.py](test_blocks.py). Passed. It is brute force for $E_5$, $E_7$, $D_4$, $D_6$, the weight-six word and the eight new block types. The larger $D$ blocks are compared with a second recursion, and merged groups are built as products. A reviewer's separate brute force of 59 profiles agreed. |
| From nonnegative coefficients to the bound on the output | [Lean](../research/Interval.lean), for every $m$. Compiled here on 22 December with Lean 4.33.0 and Mathlib; it uses only the three standard axioms. |
| Reduction from the qubit statement to self-dual codes | Written proof in the 23-input write-up, and in Lean since 24 December (`Bound27.Qubit.m3_bound`, [lean27](../lean27/README.md)). An independent AI review of the written proof found no error ([Review](#review)). |
| Classification of weight-four components, the split transforms | Written proofs in the 23-input write-up, and in Lean as part of `Bound27.bound`. |
| The new case split below | Written proof in this file, and in Lean as part of `Bound27.bound`. An independent AI review of the written proof found no error ([Review](#review)). |
| The case split against real codes | [model_test.py](model_test.py) and [aim_test.py](aim_test.py). Evidence only: 132 of the 139 systems were exercised. See [what ran](#what-the-test-on-real-codes-does). |

No human has reviewed the written parts or the Lean statements. Three separate Claude reviewers read the written parts on 22 December; see [Review](#review).

## Why the 23-input method stops, and what changes

For 23 inputs the proof fixes the weight-four components (tetrad blocks $D_{2k}$, $E_5$, $E_7$) and, when there are none, one word of weight six. Each such layout gives a linear system in the numbers of cosets of each type, and a certificate shows that the target coefficients are nonnegative on every solution.

At 25 inputs that fails. The system for one weight-six word through the root has a [rational solution with a negative margin](frontier25.py). So linear constraints for that layout cannot prove the bound.

The fix is a finer split of the layouts in which the root lies in no tetrad. It uses the positions of the weight-six words through the root. Each sub-case removes columns that cannot occur or marks a larger subcode, and all the resulting systems have certificates. The split was drafted in the Mac project on 18 December ([refine.py](refine.py), [layouts25.json](layouts25.json), unchanged copies) but had no certificates and no write-up. The certificates, the replay, the proof below and the tests were produced here.

## Setting

$D$ is the Hermitian self-dual code of length $N=26$ over $\mathbb F_4$ from Section 1 of the earlier write-up, with one distinguished site, the *root*. By Section 3 there we may assume minimum weight at least four and no self-dual direct factor on two, six or eight sites, since such a factor reduces the question to a smaller odd $n$. Words of weight four are *tetrads*. Their components are blocks of type $D_{2k}$, $E_5$ or $E_7$, and a site in no tetrad is a *singleton*.

There are 761 layouts (type of the root's component, multiset of the other components). In 736 of them the 23-input method works directly: 83 systems with minimum weight four, listed in [layouts25.json](layouts25.json). In the other 25 the root is a singleton. They are handled as follows.

## Four facts about short words through a singleton root

Assume the root is a singleton. All weights in $D$ are even.

**Fact 1.** No word of weight four contains the root. Let $U\subseteq D$ be a subcode with the root outside its support, and let $x\in D$ have weight six and contain the root. Then $x$ has the least weight in $x+U$. Otherwise some $x+u$ would have weight below six. It is nonzero at the root, its weight is even, and weight two is excluded, so it would be a tetrad through the root.

**Fact 2 ($D_4$ blocks).** Let $T$ be a $D_4$ block not containing the root, scaled so that its tetrad is $(1,1,1,1)$. Let $x$ be as in Fact 1. Orthogonality to the tetrad says the entries of $x$ on $T$ sum to zero. So $x$ meets $T$ in 0, 2, 3 or 4 sites. Four sites would be $(a,a,a,a)$ or, up to order, $(a,a,b,b)$, and adding $a$ times the tetrad lowers the weight, against Fact 1. Hence $x$ meets $T$ in

* no site, or
* two sites, with $x|_T=(a,a,0,0)$ up to order, or
* three sites, with $x|_T=(1,\omega,\omega^2,0)$ up to order, since three nonzero entries with sum zero are distinct.

Scaling all of $T$ by $a^{-1}$ keeps the tetrad's span and gives $(1,1,0,0)$. As $x$ has five sites besides the root, it meets no $D_4$ block, or the numbers of sites in the $D_4$ blocks it meets are $(2)$, $(3)$, $(2,2)$ or $(2,3)$.

**Fact 3 ($D_6$ blocks).** Let $T$ be a $D_6$ block not containing the root, with subcode $\{(a,a,b,b,c,c):a+b+c=0\}$. Orthogonality says the three pair sums of $x|_T$ equal one value $d$. By Fact 1, $x|_T$ has least weight in its coset of that subcode. A [finite check of all 16 cosets](test_blocks.py) shows the least weight is 0, 2, 3 or 4, and that every vector of least weight is, up to permuting pairs, swapping inside pairs and one common scalar,

$$(1,1,0,0,0,0),\qquad(0,1,0,1,0,1),\qquad(\omega,\omega^2,0,1,0,1).$$

The same check for $D_4$ confirms Fact 2: 1, 9 and 6 cosets of least weight 0, 2 and 3, and 1, 3, 6 and 6 cosets of least weight 0, 2, 3 and 4 for $D_6$. The test `test_normal_forms` in that file shows only that each coset contains a normal form of least weight. That *every* vector of least weight is a normal form was checked by two separate enumerations: 43 such vectors for $D_4$ and 106 for $D_6$, with no exception. The counts also follow by hand ($1+18+24$ and $1+9+24+72$).

Facts 2 and 3 hold in any layout. They are used below only where every block is a $D_4$, or the only block is a $D_6$. There the nonzero entries of $x$ outside the blocks sit on the root and on singletons. Scaling those coordinates makes them 1. Coordinate scalings preserve the Hermitian form because $c^3=1$, and they preserve all weights.

**Fact 4 (pairs).** Let $x,y$ be words of weight six through the root whose supports share the root and exactly one more site $s$. Scale coordinates so that $x$ is all-one on its support. Orthogonality gives $y_{\rm root}+y_s=0$. Replace $y$ by a scalar multiple with $y_{\rm root}=y_s=1$ and scale its four other sites to 1. So the pair spans the code generated by $(1,1,1,1,1,1,0,0,0,0)$ and $(1,1,0,0,0,0,1,1,1,1)$ on ten sites, the first being the root and the second $s$.

## The split

In every system below all tetrad blocks are marked in full. Then every tetrad lies in the marked subcode, so a coset other than the subcode itself has least weight at least six. This is the filter "minimum 6". The exclusions are named as in [refine.py](refine.py).

| Layout (root a singleton) | Sub-case | Marked subcode | Columns removed | Systems |
| --- | --- | --- | --- | ---: |
| No tetrads | No word of weight six through the root | none | weight six through the root (`no6`) | 1 |
| | Some such word $x$, and no other one shares exactly the root and one more site with it | $\langle x\rangle$ (`w6`) | weight six through the root with one more site in $x$ (`unpaired`) | 1 |
| | Some pair as in Fact 4 | the pair (`p10`) | none | 1 |
| $k$ blocks $D_4$ only, $1\le k\le 6$ | No word of weight six through the root | the blocks | `no6` | 6 |
| | Such words exist and none meets a block; take one, $x$ | $\langle x\rangle$ and the blocks | weight six through the root meeting a block (`avoid`) | 5 |
| | Some such $x$ meets blocks in $(2)$, $(3)$, $(2,2)$ or $(2,3)$ sites | $x$ with the blocks it meets (`c4_2`, `c4_3`, `c44_22`, `c44_23`), and the other blocks | none | 20 |
| One block $D_6$ only | No word of weight six through the root | the block | `no6` | 1 |
| | Some such $x$ misses the block | $\langle x\rangle$ and the block | none | 1 |
| | Some such $x$ meets the block in 2, 3 or 4 sites | $x$ with the block (`c6_2`, `c6_3`, `c6_4`) | none | 3 |
| 17 other layouts | none needed | all blocks | none | 17 |

That is 56 systems. With the 83 above, 139.

**Why each row is exhaustive.** With no tetrads: either no weight-six word contains the root, or some pair of them shares exactly the root and one more site, or neither. In the last case any such word $x$ is unpaired. With $D_4$ blocks: either no weight-six word contains the root, or none of them meets a block, or one does, and Fact 2 lists how. With one $D_6$: the chosen $x$ either misses the block or meets it as in Fact 3. A sub-case whose sites do not fit in 26 cannot occur, and the code skips exactly those. For six $D_4$ blocks only one singleton remains besides the root, so $x$ must take four or five sites from blocks, which leaves $(2,2)$ and $(2,3)$.

**Why the removed columns are empty.** A column is a coset type of the marked subcode, with the weights on each group of sites. `no6`, `unpaired` and `avoid` remove the types that contain a word the sub-case forbids. The marked subcodes are subcodes of $D$ supported on the stated sites, so Section 4 of the earlier write-up applies as before: the restriction of any word of $D$ to a marked group is orthogonal to the marked subcode there.

**The 17 other layouts.** They are the multisets of $D_4$, $D_6$, $E_5$ and $D_8$ blocks listed by `refine` for which marking every block is already enough. Equal blocks are merged into one weight group (`r`, `u`, `v` for $D_4$, $D_6$, $E_5$). The one exception is five $D_4$ blocks with one $E_5$, where the $D_4$ blocks form two groups, of two and of three. A finer grouping is equally valid.

## Reproducing

```sh
python3 -B -S test_blocks.py
python3 -B -S refine.py bounds25.jsonl.gz
python3 -B -S check_bounds.py ../research/bounds.json
```

The second command reads `layouts25.json`, rebuilds the 139 systems, checks that the 83 minimum-four systems cover every layout with the root in a tetrad and that all remaining layouts get their refined systems, and replays every identity. Expected output:

```
n=25  cases=761  systems=139
Passed 3614 identities and 405990 integer coefficient comparisons.
```

The third replays the 23-input certificates, which the reduction to smaller sizes needs. It passed here too: 1,464 cases, 151 systems, 3,056 identities ([log](replay23.log)).

To regenerate the certificates (needs `python-flint`, `numpy`, `scipy`; about two minutes on twelve cores):

```sh
python -B run25.py out $(seq 0 138)
```

[run25.py](run25.py) writes one file per system and records any coefficient it cannot certify. None failed. `bounds25.jsonl.gz` is those 139 proofs in plan order.

## Files

| File | Origin |
| --- | --- |
| `split_bounds.py`, `find_bounds.py`, `check_bounds.py`, `coverage.py`, `short_spans.py`, `refine.py`, `find25.py`, `layouts25.json`, `frontier25.py`, `frontier25.json`, `test_blocks.py`, `plans.json` | Unchanged copies from `../research/`, last edited there 18 December 2026 |
| `run25.py`, `bounds25.jsonl.gz`, `replay25.log`, `replay23.log`, `out/` | Certificates and replays produced here, 22 December 2026 |
| `model_test.py`, `target_test.py`, `row_test.py`, `aim_test.py`, `modeltest/`, `rowtest/`, `aimtest/` | Tests on real codes, written here |
| `review/` | The reviewers' own scripts and logs, 22 December 2026. They are evidence, not part of the proof |
| `probe27.py` | First look at 27 inputs |

## What the test on real codes does

The replay proves the identities. It cannot tell whether the split assigns the right system to a code. [model_test.py](model_test.py) checks that on actual codes of length 26. It plants blocks and weight-six words, completes them to a random self-dual code, classifies the tetrads and the weight-six words through the root exactly as above, and confirms that

* every component is of a listed type, and every weight-six word through a singleton root meets blocks as Facts 2 and 3 say,
* every coset of the marked subcode is one of the columns the selected system keeps,
* the bound itself holds for that code.

Codes with a word of weight two or a self-dual factor on six or eight sites are skipped, as in the proof.

**Result, 22 December.** 300 codes were generated from 90 planted structures, plus extra codes aimed at the one system the first runs missed. 13 were skipped (9 had a self-dual factor, 4 a word of weight two). On the other 287 the test made 468 system checks. None failed. They exercised 93 of the 139 systems: all 56 refined ones and 37 of the 83 with minimum weight four. An early run was stopped to change its settings. Its 83 completed checks are included, but its unfinished codes are not among the 287. Logs are in `modeltest/`.

[row_test.py](row_test.py) goes one step further on 13 codes and 15 systems (logs in `rowtest/`). It inserts the actual coset counts into every row the certificates use. Every split MacWilliams row vanished, every inequality row was nonnegative, and every identity reproduced the coefficient computed directly from the code's weight enumerator.

One of those codes is the five-qubit code concatenated with itself. It has five $E_5$ blocks and a singleton root, and its endpoint coefficient for the sign $-1$ is exactly 0. So the bound is attained at 25 inputs, as the fixed point of the five-qubit map requires.

**Second pass, 22 December.** [aim_test.py](aim_test.py) aims at the 46 systems with minimum weight four that the first pass did not reach. For each it plants the root block and the other blocks of a layout assigned to that system, completes to a random code, and runs the row-level check above, with the cap row tested whether or not a proof uses it. It made 110 checks on 110 codes (51 further codes were skipped: 38 had a word of weight two, 13 a self-dual factor). None failed. They reached 39 of the 46 systems. Logs are in `aimtest/`.

Together the two passes exercised **132 of the 139 systems** on real codes. The other seven are `('d24',)`, `('d22',)`, `('d4','d22')`, `('s1','d24')`, `('d4','d20')`, `('e5','d18')` and `('s1','d22')` (plans 1, 2, 14, 17, 18, 21, 22). Every attempt at them produced a different layout, 37 times in a row for `('e5','d18')`. The layouts they cover probably do not occur. Take a $D_{2k}$ component. If its sites carry a self-dual factor, the other $26-2k$ sites carry one too. Otherwise the component has three cosets of least weight two, each extends to a word of the code, and the parts of those words on the other sites, added to the words supported there, form a self-dual code. In both cases that code has minimum weight at least four. No such code exists on 2 or 4 sites, which rules out $D_{24}$ and $D_{22}$ in a code of length 26. On 6 sites it is the hexacode and on 8 sites it would have to contain $E_5$; a short check excludes the two layouts in question. This remark is not part of the proof and has not been reviewed. A certificate for a layout that does not occur is harmless.

The random completions are not uniform samples of all codes.

## Review

On 22 December the written parts were reviewed by three separate Claude agents. Each was given the files but not the reasoning behind them, was asked to look for an error, and wrote its own $\mathbb F_4$ arithmetic and tests. **None found an error.** No human has reviewed any of this, and the reviewers are the same kind of model as the author.

| Review | Scope | What it ran | Result |
| --- | --- | --- | --- |
| Foundations | Sections 1 to 5 of the [earlier write-up](../research/README.md): from stabilizer codes to self-dual codes, the output formula, the reduction, the classification of components, permitted columns and the cap, both families of rows, the coefficient criterion | Output formula against direct simulation on 37 codes with 5 to 11 qubits. Components of 7,600 random codes of length 8 to 20. Both row families on 1,200 random codes, each with two random partitions of the sites (265,478 rows of each family) | No error. All 14,351 components were of a listed type or a self-dual factor on six or eight sites. Every equality row was exact and every inequality row nonnegative |
| Case split | Facts 1 to 4 and [the split](#the-split) | Exhaustive enumeration for Facts 2 to 4. The split followed on 548 random codes of length 16 to 22 and 87 of length 26. Negative controls | No error. No violation on any code. A sub-case's columns applied to a code outside that sub-case failed, as it should |
| Software | The plan list, the systems, the column filter, the local profiles, the replay | Its own recount of the columns of all 139 systems. Its own program for all 3,614 identities. Tampered certificates | No error. The same 15,615 columns. All identities confirmed. Every wrong certificate was rejected |

Their scripts and logs are in [review/](review). One reviewer's claim did not hold as stated. It reported a shape test on all seven new block types, but its script ran six. The seventh, `c44_23`, was run afterwards with the same script: 532 placements of the word, no mismatch ([log](review/case_split/shapes_c44_23.out)).

**Changes made to this file after the reviews.** The description of `test_blocks.py` no longer calls all of it brute force. Fact 3 no longer cites a test for more than the test shows; the full statement rests on separate enumerations. Fact 1 spells out its last step. Fact 2 says "up to order" and includes the case of meeting no block. The scope of Facts 2 and 3 is stated. The exception to merging in the 17 other layouts is stated.

**Gaps noted in the earlier write-up.** That folder is kept as copied, apart from a dated note at its top, so they are listed here. None affects correctness.

* Section 3 says a self-dual factor away from the root multiplies numerator and denominator by the same positive quantity. Positivity is not argued there. The quantity is the acceptance probability of the factor's own projector, as in Section 1, so it is positive for $3t^2<1$.
* Section 3's classification leaves some steps implicit: why a tetrad outside the paired subcode meets it in one whole pair or in one site of every pair, why no further tetrad fits inside the seven sites of $E_7$, and that the six-site exclusion is also used in the $D_{2k}$ branch.
* Section 4's rule for permitted columns needs each marked block to be a whole component, and a singleton root only when the root lies in no tetrad. The code enforces both.
* Section 4's cap on unmarked tetrads is in fact an equality. That gives an extra equation, which may help at 27 inputs.

**Fragile point in the code.** The exclusion `avoid` reads the merged $D_4$ group by its position. That is right for every system used here, where the $D_4$ blocks not met by the word always form one group.

**What the reviews did not cover.** They sampled codes; a sample is not a proof. The seven systems listed [above](#what-the-test-on-real-codes-does) were never exercised on a code. The citations of Kalra and Prakash and of Rall for the correspondence in Section 1 were not checked against the papers, though the correspondence itself was re-derived and simulated.

## Prior work

Searched on 22 December 2026: the A40 entry, the issue trackers of Open Quantum Problems and Physics Commons, arXiv and the web. **No earlier result was found that covers every $M_3$ code at 23 or 25 inputs.** Through 19 inputs the statement at the threshold is known.

| Source | Covers | Relation to this bound |
| --- | --- | --- |
| [Kalra and Prakash](https://arxiv.org/abs/2501.10163v3), Section 3.3 (v1 January 2025) | Every $[[n,1]]$ $M_3$ code with $n<20$, identical T inputs, from the published classification of self-dual codes up to length 20. None beats the five-qubit threshold. | Same class and inputs. So $n\le19$ at the threshold is theirs. They state that no classification exists for $n\ge23$ and list putative enumerators at 19 to 35. |
| Hernandez, [Physics Commons #534](https://github.com/OpenRSI-Foundation/physics-commons/issues/534), 11 December 2026, open with changes requested | The same codes with $n\le19$ and any mix of T and antipodal inputs, at the threshold point. At 21 inputs only the 723 codes of minimum weight 8. | Mixed T and antipodal inputs are **not** covered here. Here every code at 21, 23 and 25 inputs is covered, without a classification. |
| Belenky, [Physics Commons #165](https://github.com/OpenRSI-Foundation/physics-commons/issues/165), 3 December 2026, accepted | 1,420 shortened four-circulant codes at 23 inputs, and sampled searches at 21 to 27. | One family. It lists general codes at 23, 25 and 27 inputs as open. |
| Petkov, [OQM #187](https://github.com/jpbruneton/open_quantum_problems/issues/187) and [preprint](https://hexagonmath.org/2612.05958v1), 22 December 2026 | 6,322 shortened double-circulant codes with at most 29 inputs, on the whole interval up to the threshold. Also a bound near the stabilizer octahedron for all protocols. | One family. Its abstract leaves other codes open. |
| Mahmud, [OQM #73](https://github.com/jpbruneton/open_quantum_problems/issues/73), 3 December 2026 | Eight of the Kalra–Prakash enumerators cannot occur. | Specific weight distributions. This bound implies the three at 23 and 25 inputs, since each would give a threshold above the five-qubit one. |
| Titov, Physics Commons [#270](https://github.com/OpenRSI-Foundation/physics-commons/issues/270), [#274](https://github.com/OpenRSI-Foundation/physics-commons/issues/274), [#1043](https://github.com/OpenRSI-Foundation/physics-commons/issues/1043), [#1050](https://github.com/OpenRSI-Foundation/physics-commons/issues/1050) | All stabilizer codes with at most 11 inputs, and tree protocols. | Wider class, fewer inputs. |
| [Sethi](https://arxiv.org/abs/2610.37807) and [Physics Commons #4101](https://github.com/OpenRSI-Foundation/physics-commons/issues/4101) | A shell around the stabilizer octahedron that shrinks with the number of inputs. | Different kind of bound. |
| [Zurel, Jana and de Silva](https://arxiv.org/abs/2603.18560) | Quadratic-residue codes with a transversal $M_3$ gate, including one of length 23. None beats the five-qubit code. | Examples, no exclusion. |

Two further points from this reading.

* Kalra and Prakash restrict to $n\equiv\pm1 \pmod 6$, since otherwise pure T inputs are accepted with probability zero. So the lengths they consider are 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35. Among those, this work adds **23 and 25**. The next one is 29, and it needs 27 as a step because the reduction uses every smaller odd size.
* Their highlighted candidate is a putative $[[29,1,7]]$ code. The Lean exclusions in [CandidateSpectra.lean](../A40/CandidateSpectra.lean#L124) already rule out that weight distribution. A bound for every code at 29 inputs would be stronger.

Limits of the search. The papers were read through their abstracts and the sections quoted, not in full. The Physics Commons pages for PC-293 and PC-1 did not load, so their own summaries were not read; the tracker issues were. [Balada Gaggioli and Mareček](https://arxiv.org/abs/2610.31115) and [Gao, Yuan and Yao](https://arxiv.org/abs/2612.10263) concern the other magic state and give no threshold bound. [Baek and Kim](https://arxiv.org/abs/2612.10610) classify the 26,924,931 Hermitian self-dual $[24,12,8]$ codes, which is not a classification of all codes of length 24.

## 27 inputs

[probe27.py](probe27.py) tries the three tetrad-free systems at 27 inputs. `w6` with `unpaired` still has certificates. `no6` fails for three coefficients, but splitting it as at 23 inputs works: minimum weight eight, or a weight-six word away from the root with `no6`. `p10` fails for one coefficient, the endpoint with sign $-1$, and needs a new sub-case. None of the layouts with tetrads has been tried at 27. Note that 27 is not itself a length at which these codes can distill (see Prior work). Its use is as the step to 29.
