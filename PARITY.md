# Reductions for short parity checks

The [direct scan](README.md) covers all 1,274,068 connected twelve-site classes, including the 195,455 with minimum stabilizer weight four. The following reductions give a second argument for minimum weights below four at this size. They can also be used at larger sizes when the corresponding smaller hull bounds are available.

The reduction argument uses the [finite convex-hull calculation through ten inputs](README.md) and the following reductions. The matrix identities have independent exact-arithmetic checks. The conversion of a stabilizer circuit to a graph and the reductions of general tensor networks are mathematical arguments outside Lean.

## Setup

Let $s=\sqrt7$, $t=1/s$, $A=X+Y+Z$, $T=(I+tA)/2$ and $B=(I-sA/3)/2$. A success in the original problem gives a **negative** contraction of a stabilizer projector with one B and eleven T factors. The input transpose can be absorbed in the local Clifford choices since all eight input orientations are equivalent.

Suppose a stabilizer word is supported on two or three sites. Independently cycle X, Y, Z at each site until the word is a signed product of Z operators. This cycle fixes both T and B. Denote the required parity by $e=\pm1$. In that sector use the isometry $V_e$ that appends the XOR of the other bits, flipped if $e=-1$. It is implemented by CNOTs and a computational basis ancilla. Removing the appended qubit with this isometry leaves a stabilizer vector. Consequently contracting a test operator M on the chosen sites is equivalent to contracting $V_e^\dagger M V_e$ on one fewer site.

An isolated product component was already handled in the graph reduction. A contraction against an input Pauli eigenstate also leaves zero or a stabilizer vector, by the stabilizer measurement rule. In these arguments a single uncontracted site can be designated the output even if that was not its original role. The finite graph calculation tested every choice.

## Two sites

For two input sites the normalized even-parity output has absolute Bloch coordinates $(0,1/4,s/4)$, and the odd-parity output has $(0,1/3,0)$ up to permutations. Both have coordinate sum below one, so are mixtures of stabilizer states.

If one site is the output, decode the parity first and leave the resulting one site uncontracted. Its state after the ten other inputs is in the hull H of the six Pauli eigenstates and the eight T orientations. Encoding this state back and contracting the other parity leg with T performs entrywise multiplication by T up to a bit flip or transpose. On the eight T vertices this gives the same two absolute triples as above, up to permutations. On a Z eigenstate it gives a Z eigenstate and on an X or Y eigenstate it gives a T orientation. The unnormalized operation is linear, so the output stays in the cone over H.

## Three input sites

Define $E_e(U,V)$ by encoding $U\otimes V$ using $V_e$ and averaging over the six permutations and the simultaneous interchange of X and Y on all three sites. The interchange acts by entrywise conjugation followed by the phase gate on every qubit. This is an algebraic symmetry of the Hermitian matrices. Each transformed preparation is individually available, since conjugation preserves Clifford circuits up to conjugating the gates and takes T to another Clifford orientation. No antiunitary operation is needed.

Write X, Y and Z in the argument of E for their positive eigenstates. Write $\Pi_e=(I+eZZZ)/2$. The following equalities are between unnormalized operators.

```math
\begin{aligned}
2\Pi_+T^{\otimes3}\Pi_+={}&
\tfrac{3-7t}{14}E_+(X,X)
+\tfrac{3-3t}{14}E_+(Y,X)\\
&+\tfrac{1+6t}{7}E_+(Z,Z)
+\tfrac37 E_+(T,Y),\\
2\Pi_-T^{\otimes3}\Pi_-={}&
\tfrac{5-5t}{7}E_-(Z,X)
+\tfrac{18t-6}{7}E_-(Z,Z)
+\tfrac{8-14t}{7}E_-(T,Y).
\end{aligned}
```

All weights are positive. Only one term per line requires a T input. The other legs can be eliminated by stabilizer contractions. Thus a negative contraction of the original test would give a negative contraction with at most nine noisy inputs. This step saves two inputs at **any** size.

[Parity.lean](A40/Parity.lean) checks the coefficients for any linear score in the four invariant coordinates. Indeed, anticommuting words vanish, permutation and simultaneous interchange identify the two single-axis and mixed transverse pairs, and multiplication by the fixed parity determines the complementary words. For Bloch triples $(a,b,c),(d,f,g)$, the four coordinates I, XX, XY and Z after averaging are

```math
\left(1,\frac{ad+bf+a+d-e(ag+cd)}6,
\frac{af+bd+b+f+e(bg+cf)}6,\frac{c+g+ecg}3\right).
```

The projected input has coordinates $(1+et^3,t^2-et^3,t^2+et^3,t+et^2)$ with the factor two in the identities above. [parity_check.py](parity_check.py) checks all 64 matrix entries on each line using rational arithmetic in $\mathbb{Q}(i,\sqrt7)$.

## Output and two input sites

This case needs the stronger hull bound. Define a facet operator by $F=(I+uX+vY+wZ)/2$, where the absolute coefficients are a permutation of $(1,1,s-2)$. Every state in H has nonnegative pairing with every F, as one checks at each of the fourteen vertices.

[output_check.py](output_check.py) gives a finite certificate for each parity. It expresses

```math
2 V_e^\dagger(T\otimes T\otimes B)V_e
```

as a positive linear combination of six averaged Clifford conjugates of $F\otimes R$, where R is a Pauli eigenstate or a T orientation. The average uses the input swap and the simultaneous X/Y interchange on the encoded three sites. Both preserve the sector. The latter conjugates the encoded Clifford to a Clifford and maps each type of factor into its allowed family.

The script specifies each two-qubit Clifford by images of the X and Z generators. The lower two bits of a label give X support and the upper two bits give Z support. It checks anticommutation within each pair, commutation across pairs and distinct images for all sixteen words. Such a map is realized by a Clifford. Choose a common positive eigenvector of the two image Z operators, then apply the two image X operators to generate the other three orthonormal basis vectors. The four vectors give the desired unitary.

The weights are obtained by solving a small linear system over $\mathbb Q(\sqrt7)$, checking exact positivity, and substituting into **all** sixteen Pauli coordinates. A separate matrix calculation in the same script checks the decoded result directly. The [saved coefficients](results/parity.log) give the two rational components of each weight in the order of the seed lists.

Move the Clifford onto the remaining stabilizer vector in each term. R uses at most one noisy input, in addition to the nine untouched noisy inputs. The finite calculation therefore puts the normalized state at the F site in H. Each contribution is nonnegative. This excludes strict gain in the original branch.

## Two checks on the same four sites

The [four-site check](four_check.py) uses a simultaneous eigenspace of the all-X and all-Z checks. It decodes this four-dimensional space to two qubits. The script verifies 32 exact identities, covering both parity signs for each check, four counts of reversed Y signs on the first three legs and the presence or absence of the output on the last leg. For an input-only block the columns are Clifford images of two vertices of H. With an output the columns use one facet and one vertex. The check solves for the weights from [column indices](four-seeds.json), verifies positivity and reconstructs every matrix entry.

These reductions alone give no induction for arbitrary inputs. In particular a single weight-four check need not have a second check on the same support.
