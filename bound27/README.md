# The one-output $M_3$ bound at 27 inputs

22 December 2026. **A40 stays open.** This folder extends the [25-input bound](../bound25/README.md) by one size, as the step towards 29 inputs. Read that write-up first, and Sections 1 to 5 of the [23-input write-up](../research/README.md). Both are used here unchanged.

**Proposed computer-assisted theorem.** Take any $[[27,1]]$ qubit stabilizer code whose signed stabilizer group is invariant under the simultaneous cyclic permutation $X\to Y\to Z\to X$. Postselect on its codespace and decode by a Clifford. On identical independent inputs $\rho_t=\tfrac12(I+t(X+Y+Z))$ with $7t^2\le1$, each absolute output Bloch coordinate is at most $|t|$.

With the earlier results this gives the same statement for every odd $n\le27$. The scope is the same as before: one output, the invariant codespace in every round, identical T-axis inputs. Kalra and Prakash consider only $n\equiv\pm1\pmod 6$ (see [Prior work](../bound25/README.md#prior-work) at 25), so 27 is not itself a length of interest. It is needed because the reduction at 29 inputs uses every smaller odd size.

## Status of each part

| Part | How it is checked |
| --- | --- |
| Everything below for self-dual codes: every Hermitian self-dual code over $\mathbb F_4$ of length at most 28, with any root, has $3A(t)\pm B(t)\ge0$ when $7t^2\le1$ | [Lean](../lean27/README.md), theorem `Bound27.bound` in `Final.lean`, with only the standard axioms and no `native_decide`. Built and checked here on 23 December. The systems, designs and trees are Lean data generated from the files of this folder. No human has reviewed the Lean statements. |
| 9,464 linear identities in 338 systems, covering 1,090 layouts | [Exact replay](check27.py) with Python integers only. Passed here on 22 December ([log](replay27.log)). |
| Every layout, and every sub-case of every case tree, has a system | The same replay. It lists the 1,090 layouts again, and recomputes the meeting patterns and every child of every node from scratch. Nothing is read from the search logs. |
| Where a weight-six word can meet a block, and the normal forms used there | [test_designs.py](test_designs.py). Passed. Brute force over all symmetries for $D_4$, $E_5$ and $D_6$; for $E_7$, $D_8$ and $D_{10}$ the orbit of the normal form under a few symmetries, each checked, equals the whole set. |
| Coset profiles of the marked subcodes | Computed by enumeration inside the replay. The replay reads no cache. |
| From nonnegative coefficients to the bound on the output | [Lean](../research/Interval.lean), unchanged. |
| Reduction from the qubit statement to self-dual codes | Written proof in the 23-input write-up. Not in Lean. Reviewed by AI for the 25-input work ([Review](../bound25/README.md#review)). |
| Classification of weight-four components, the split transforms | Written proofs in the 23-input write-up, and in Lean as part of `Bound27.bound`. |
| The case split at 27 inputs, below | Written proof in this file, and in Lean (`Tree.lean`, `SixWords.lean`). The written proof is **not reviewed by anyone**. |
| The case split against real codes | [tree_test.py](tree_test.py) on codes of length 28. Evidence only. See [what ran](#tests-on-real-codes). |

## How the layouts are covered

$D$ is the Hermitian self-dual code of length $N=28$ over $\mathbb F_4$ with a distinguished root site, as in Section 1 of the 23-input write-up. By Section 3 there we may assume minimum weight at least four and no self-dual direct factor on two, six or eight sites. A *layout* is the type of the root's tetrad component (a singleton if the root lies in no tetrad) and the multiset of the other components.

| Layouts | How they are covered | Systems |
| ---: | --- | ---: |
| 1,024 | As at 23 inputs: the root's component and some others are marked, minimum weight four, with or without a cap on the unmarked tetrads. Found by [find_layouts.py](find_layouts.py). | 111 |
| 1 | The root lies in a $D_4$ and there is no other tetrad. [Split in two](#root-in-a-lone-d4). | 2 |
| 42 | Singleton root. Every block marked, minimum weight six. | 42 |
| 23 | Singleton root. [Case trees](#singleton-root-case-trees). | 183 |

Every row of the table is checked by the replay: for each of the 1,090 layouts it finds the systems that apply, and for the last row it walks the trees.

## Root in a lone D4

At 27 inputs the minimum-four system for a root in a $D_4$ with no other tetrad fails for the target with sign $+1$ and $k=13$, both without a cap and with the cap at zero. Split by the words of weight six that avoid the root's block.

* Some such word exists. Its support is six singletons, so scaling those sites makes it all-one. Mark the block and this word, minimum six (`('d4','w6')`).
* None exists. Mark the block, minimum six, and remove the columns that contain a weight-six word inside the unmarked sites (`('d4',)` with `free6`).

Minimum six is valid in both because every tetrad lies in the marked block.

## Singleton root: case trees

Assume the root lies in no tetrad. Mark every block. If that system has a certificate, the layout is done; this happens for 42 layouts. For the other 23 the words of weight six through the root are used.

### Three facts

**Fact 1** is Fact 1 of the [25-input write-up](../bound25/README.md#four-facts-about-short-words-through-a-singleton-root): if $U\subseteq D$ has the root outside its support and $x\in D$ has weight six and contains the root, then $x$ has least weight in $x+U$.

**Fact 2 (meeting numbers).** Let $B$ be a block not containing the root, and $x$ as in Fact 1. Then $x|_B$ is orthogonal to $B$ and, by Fact 1 with $U=B$, has least weight in $x|_B+B$. Since $x$ has five sites besides the root, $x$ meets $B$ in no site or in a number of sites that is the least weight of a nonzero coset of $B$ in its dual and at most five:

| Block | $D_4$ | $D_6$ | $D_8$ | $D_{10}$ | $E_5$ | $E_7$ |
| --- | --- | --- | --- | --- | --- | --- |
| Sites met | 2, 3 | 2, 3, 4 | 2, 4, 5 | 2, 5 | 3 | 3 |

[test_designs.py](test_designs.py) computes these sets from the generators. Its generators give the same coset profiles as the blocks the systems use. No layout that needs a case tree has a block of another type, and the replay checks that.

**Fact 3 (normal forms).** For each block type and each number $h$ in the table, the symmetries of the block act transitively on the vectors of $B^\perp$ with $h$ nonzero entries that have least weight in their coset. A symmetry is a permutation of the block's sites with a scaling of each site by $1$, $\omega$ or $\omega^2$ that maps $B$ to itself. Applied to the whole code it preserves the Hermitian form, all weights, the root and every other block. So $x|_B$ may be taken to be one fixed vector (`REPS` in [designs.py](designs.py)). The orbits have 18 and 24 vectors for $D_4$; 9, 24 and 72 for $D_6$; 12, 48 and 192 for $D_8$; 15 and 96 for $D_{10}$; 30 for $E_5$; 21 for $E_7$. The sites of $x$ outside all blocks are singletons and are scaled to 1, as is the root.

### The split of a layout

Let $L$ be the multiset of blocks. All blocks are marked in every system below, so every tetrad lies in the marked subcode and the filter "minimum 6" applies.

1. **No weight-six word through the root.** Remove those columns (`no6`). Where this fails, split once more: no weight-six word inside the unmarked sites either (`no6` and `free6`), or one, which is marked as a group of six (`w6`, with `no6`).
2. **Some, and none meets a block.** Mark one such word $x$ (`w6`) and the blocks. In every system of this tree the columns with a weight-six word through the root that meets a block are removed, which is this hypothesis.
3. **Some such word meets the blocks in a pattern $\pi$.** A pattern lists the blocks met and the number of sites in each, from the table above, at most five in all. By Fact 3 the word is the fixed vector on each block it meets and 1 elsewhere. Mark it with the blocks it meets (a design `c...` in [designs.py](designs.py)) and the other blocks.

The cases cover every code: either there is no such word, or there is and none meets a block, or one does, and then in one of the listed patterns. Patterns that need more than 28 sites cannot occur and are skipped. There is one tree for each remaining pattern.

### Growing a tree

A node is a marked subcode $S$ through the root, written on a few sites and called a design, together with the blocks it does not touch. Its system has minimum six. If the system has a certificate, the node is a leaf. Otherwise the search names a set $E$ of *types* of weight-six words through the root: a type is the list of weights of a word on the groups of sites. Then either

* no word of a type in $E$ lies outside $S$. The columns of cosets that contain such a word are then empty and are removed, keeping $S$'s own column. This system has a certificate. Or
* some word $z$ of a type $\tau\in E$ lies outside $S$. Each way it can sit gives a child: $S$ with $z$ and the blocks $z$ meets.

The children of $(S,\tau)$ are listed by [tree.py](tree.py) as follows. $z$ is scaled to be 1 at the root. On the sites outside every marked group it is 1, by scaling those sites. On a block that $S$ does not touch it is zero or the normal form of Fact 3; the symmetry used fixes $S$. On the sites of $S$ every position and every value is tried. A placement is dropped only if $z$ lies in $S$, or if the span would contain a word of weight below six that is not in the span of the blocks, which no code in the layout allows. Distinct spans give distinct designs. Their sites are grouped by colour refinement; any grouping gives valid systems, and this one keeps them small.

Two designs with the same group sizes, the same remaining blocks and the same coset profiles have the same system, so one certificate serves both. The search therefore names one of them. The replay does not rely on this: it follows every design separately, and when such a node is split further it lists the children of each design.

The 23 layouts need 158 node systems and 25 systems for the first case of the split. Of the nodes, 148 are at the top of a tree, 9 at depth one and 1 at depth two; only 10 are split further. The largest system has 1,765 columns.

### Why the removed columns are empty

A column is a coset type of the marked subcode, with the weights on each group of sites. Each exclusion removes the types that contain a word the case forbids: `no6` a weight-six word through the root, `free6` a weight-six word inside the unmarked sites, and `tA.B.C!` a word of that type in a coset other than $S$. The marked subcodes are subcodes of $D$ supported on the stated sites, so Section 4 of the 23-input write-up applies as before.

## Prior work

Not searched again for this size. The [search of 22 December](../bound25/README.md#prior-work) found two results at 27 inputs, both for single families: Belenky's sampled search, which lists general codes at 27 inputs as open, and Petkov's 6,322 shortened double-circulant codes with at most 29 inputs. No result for every $M_3$ code at 27 inputs was found.

## Reproducing

```sh
python3 -B -S test_blocks.py
python3 -B test_designs.py
python3 -B check27.py bounds27.jsonl.gz -j 16
```

`certify27.py pack` collected the certificates, one file per system in `certs27/` (not included here), into `bounds27.jsonl.gz`. The last command needs only the standard library. It computes every coset profile from the designs, which takes about a minute, and then replays every identity. Here it took 8½ minutes with 16 workers (56 minutes of processor time). "Direct" in its output means the minimum-four systems. Expected output:

```
n=27  layouts=1090  systems=338  (62 s)
   1024  direct
      1  root in a lone D4
     23  singleton root, case tree
     42  singleton root, every block marked
  case-tree nodes: 163 designs under 158 systems
Passed 9464 identities and 2259264 integer coefficient comparisons.
```

`bounds27.jsonl.gz` has SHA-256 `054f64a9a696e74936a2cb2ed9ae37fa20dba9b36c69813fc11b853c468f2ec5`. The reduction also needs every smaller size. The replays for 23 and 25 inputs are described in [bound25](../bound25/README.md#reproducing) and passed there.

To regenerate the certificates (needs `python-flint`, `numpy` and `scipy`):

```sh
python3 -B certify27.py list
python3 -B certify27.py run 0/1
```

`run i/m` does every $m$-th system, so the work can be split.

## Tests on real codes

[tree_test.py](tree_test.py) plants the structure of each top node and each sub-case of the trees in an actual code of length 28, completes it at random to a Hermitian self-dual code, and classifies the result from scratch: the tetrad components, the words of weight six through the root, which case of the split applies, and at each node whether an excluded word is present. It then checks that

* every coset of the marked subcode is a column of the system, and a kept one at a leaf,
* sampled equality rows vanish and sampled inequality rows are nonnegative on the actual coset counts,
* each excluded word that is present leads to one of the children [tree.py](tree.py) predicts, with the same groups and coset profiles,
* at a leaf, a few identities of the stored certificate reproduce the coefficients computed directly from the code,
* the bound itself holds for the code.

**Result, 22 December.** Four rounds, the last two aimed at the layouts with four or five $D_4$ blocks, which finished last. 602 codes. In 28 of them the random completion produced a layout covered without a tree and in 8 the root landed in a block; for those only the bound itself was checked. The others made 702 leaf checks, 17,712 equality rows and 17,684 inequality rows, and reproduced 2,678 certificate identities from actual coset counts. **None failed.** The bound held for every code; the smallest coefficient $L_{s,k}$ was $2.48\times10^{11}$.

They reached **182 of the 183** systems of the case trees and their first sub-cases. The one not reached is `('s1','d4','u18')` with `no6`: a code with a $D_4$, three $D_6$ and no weight-six word through the root. Logs are in `treetest/`; [tree_test_summary.py](tree_test_summary.py) produces these counts.

The random completions are not uniform samples of all codes. Counting the words of a code of length 28 is done in blocks, by [codes.py](codes.py); [codes_test.py](codes_test.py) compares that with a direct count on codes of length 16 and 20.

## Files

| File | Role |
| --- | --- |
| `check27.py`, `check_bounds.py`, `split_bounds.py`, `coverage.py`, `designs.py`, `tree.py`, `systems27.py` | The replay. Standard library only. `check_bounds.py` and `coverage.py` are unchanged from `bound25/`. `split_bounds.py` differs in two lines, which send the new designs to `designs.py`. |
| `bounds27.jsonl.gz`, `replay27.log` | The certificates, one system a line, and the replay log. |
| `auto_designs/` | The designs of the tree nodes, each stored under a hash of its content. The replay checks the hash. Twelve files with shorter names belong to an abandoned first run and are not used. |
| `test_designs.py`, `test_blocks.py` | Finite checks of the block facts. `test_blocks.py` is unchanged from `bound25/`. |
| `tree_test.py`, `codes.py`, `codes_test.py`, `tree_test_all.sh`, `tree_test_summary.py`, `treetest/` | Tests on real codes and their logs. |
| `find_layouts.py`, `explore.py`, `prover.py`, `exact_lp.py`, `extend.py`, `refine27.py`, `refine_part.py`, `certify27.py`, `certify_one.sh`, `fastprofiles.py`, `find_bounds.py`, `finish27.sh` | The search, and the final pack and replay. Nothing in the replay depends on it. It needs `numpy`, `scipy` and `python-flint`. |
| `layouts27/`, `tree27/`, `tree27_v3/`, `certlogs/` | Search output. `tree27_v3/` holds the seven largest layouts, rerun in pieces with the final certificate finder; for those it replaces `tree27/`. |
| `layouts25check/` | The layout search rerun at 25 inputs, as a check of `find_layouts.py` against the known result. |

The Lean proof of this bound, for every self-dual code of length at most 28, is in [`../lean27`](../lean27/README.md). Its systems, designs and trees are generated from `bounds27.jsonl.gz` and `auto_designs/`.

The step to 29 inputs is under way and not part of this version.
