# Lean proof of the one-output $M_3$ bound through 27 inputs

23 December 2026; the qubit statement added on 24 December 2026. This folder proves in Lean the bound through 27 inputs ([23 inputs](../research/README.md), [25](../bound25/README.md), [27](../bound27/README.md)), from the qubit code down to the integer certificates.

**Theorem** (`Bound27.Qubit.m3_bound` in [Qubit/Bound.lean](Bound27/Qubit/Bound.lean)). Take an $[[n,1]]$ stabilizer code with $n\le27$ whose signed stabilizer group is invariant under the simultaneous cycle $X\to Y\to Z\to X$. Put $\rho_t=\tfrac12(I+t(X+Y+Z))$ with $7t^2\le1$ on every input, postselect on the codespace and decode by a Clifford unitary to one output qubit. Then the postselection succeeds with positive probability, and each Bloch coordinate $\operatorname{tr}(\sigma\rho_{\mathrm{out}})$ of the output, $\sigma=X,Y,Z$, is real and at most $|t|$ in absolute value.

```lean
theorem m3_bound {n : ℕ} (hn : n ≤ 27) (G : Stabilizer n)
    (hk : Module.finrank ℂ (codespace G) = 2) (hcyc : CycleInvariant G)
    (U : Op n) (hU : IsClifford U) (out : Fin n) (hdec : Decodes G U out)
    {t : ℝ} (ht : 7 * t ^ 2 ≤ 1) :
    (∃ p : ℝ, 0 < p ∧ successProb G t = p) ∧
    ∀ a : Fin 3, ∃ r : ℝ, trace (pauli a.succ * output G U out t) = r ∧ |r| ≤ |t|
```

Every notion in the statement is defined with complex matrices only, in [Qubit/Defs.lean](Bound27/Qubit/Defs.lean) (130 lines, meant to be read against the problem):

- an operator on $n$ qubits is a complex matrix indexed by bit strings `Fin n → Fin 2`; `pauli = ![1, σX, σY, σZ]` with the usual matrices; a Pauli string is a tensor product of these;
- `Stabilizer n`: a finite set of signed Pauli strings $\pm P$ that contains $1$, is closed under products and does not contain $-1$ (this is the usual definition: such a set is an abelian group, and a stabilizer group never contains $\pm iP$); the codespace is the space of vectors fixed by every element, and the code projector is $\Pi=|S|^{-1}\sum_{g\in S}g$; `hk` says the code is $[[n,1]]$, that is, the codespace has dimension two;
- `CycleInvariant`: if $\pm P(s)$ is in the group, so is $\pm P(\mathrm{cycle}\circ s)$, where `cycle` sends $I,X,Y,Z$ to $I,Y,Z,X$;
- `IsClifford U`: $U^\dagger U=1$, and $UPU^\dagger$ is a Pauli string up to sign for every Pauli string $P$;
- `Decodes G U out`: $U\Pi U^\dagger$ is the projector onto the states whose qubits other than `out` are all $|0\rangle$ (any other fixed basis state of those qubits, or another output qubit, differs by a Clifford);
- `successProb G t` is $\operatorname{tr}(\Pi\rho_t^{\otimes n})$, the postselected state is $\Pi\rho_t^{\otimes n}\Pi$ divided by it, and `output G U out t` is the partial trace over all qubits but `out` of $U\rho_{\mathrm{post}}U^\dagger$.

`m3_bound` depends only on `propext`, `Classical.choice` and `Quot.sound` ([Audit.lean](Audit.lean)). [Qubit/Example.lean](Bound27/Qubit/Example.lean) (`trivial_example`) shows that the hypotheses can all be met: the trivial one-qubit code, decoded by the identity, has output Bloch coordinates exactly $t$, so the bound is also attained. [Qubit/Singlet.lean](Bound27/Qubit/Singlet.lean) (`singlet_example`) does the same for $n=3$ with a real decoder: the singlet on qubits 0 and 1 with qubit 2 free (stabilizer group $\{I,-XXI,-YYI,-ZZI\}$), decoded by the entangling Clifford $U=(X\otimes X\otimes I)(H\otimes I\otimes I)\,\mathrm{CNOT}_{01}$. It proves every hypothesis of `m3_bound`, that $U$ maps $XII$ to $-ZXI$ (no product of one-qubit gates does that), and that the output Bloch coordinates are exactly $t$. [Qubit/FiveQubit.lean](Bound27/Qubit/FiveQubit.lean) (`five_qubit_example`) shows that the bound is attained by the five-qubit code: its stabilizer group is built from its sixteen words over $\mathbb F_4$ (`ofCode`), and a circuit of 22 Hadamard, phase and CZ gates decodes it to qubit 3 ([Qubit/Circuit.lean](Bound27/Qubit/Circuit.lean) proves that such circuits are Clifford and reduces decoding to a finite computation, checked by `decide +kernel`). Each output Bloch coordinate $r$ satisfies $|r|=|t|\,|6t^4-10t^2|/(1+15t^4)$ for $7t^2\le1$, so $|r|=|t|$ at the threshold $7t^2=1$.

**The code part** (`Bound27.bound` in [Final.lean](Bound27/Final.lean)). For every Hermitian self-dual code $D$ over $\mathbb F_4$ of length at most 28, every site `root` and either sign, `0 ≤ target D root (±1) t` whenever $7t^2\le1$.

```lean
theorem bound {ι : Type} [Fintype ι] [DecidableEq ι] (D : Code ι) [Fintype D]
    (hD : SelfDual D) (hN : Fintype.card ι ≤ 28) (root : ι) (sg : Bool) {t : ℝ}
    (ht : 7 * t ^ 2 ≤ 1) : 0 ≤ target D root (if sg then 1 else -1) t
```

Here `target D root s t` is the sum over the words $x\in D$ of $3(-t^2)^{\mathrm{wt}(x)/2}$ if $x$ vanishes at the root and $s(-t^2)^{\mathrm{wt}(x)/2-1}$ otherwise ([Factor.lean](Bound27/Factor.lean)). This is $3A(t)+sB(t)$ in the notation of Section 1 of the [23-input write-up](../research/README.md#1-the-output-coordinate), so the theorem says $|B(t)|\le3A(t)$. `SelfDual` ([Basic.lean](Bound27/Basic.lean)) means Hermitian self-orthogonal with twice the dimension equal to the length. `Code`, the field `Letter` (as `QuadraticAlgebra (ZMod 2) 1 1`), the Hermitian form and the weight come from [quaternary/math](quaternary/math/HermitianDimension.lean).

`Bound27.bound` also depends only on the three standard axioms. No module uses `sorry`, `native_decide`, `axiom`, `implemented_by` or `extern`. The certificates, designs and case trees are Lean data, checked by `decide +kernel`.

**From the qubit code to the self-dual code** ([Qubit/](Bound27/Qubit), about 1,500 lines). This is Section 1 of the [23-input write-up](../research/README.md#1-the-output-coordinate), following Kalra and Prakash. Label $I,X,Y,Z$ by $0,1,\omega,\omega^2\in\mathbb F_4$.

- `Stab`: the labels of the group form an $\mathbb F_4$-linear code $C$ (the product rule gives sums, the cycle gives multiplication by $\omega$); the element with label $x$ is $i^{\mathrm{wt}(x)}P(x)$, which is where the cycle fixes the signs; $C$ is Hermitian self-orthogonal because the elements commute; and $|S|=|C|$.
- `Dim`: $\Pi$ is idempotent and projects onto the codespace, and $\operatorname{tr}\Pi=2^n/|S|$, so a codespace of dimension two means $2^n=2|S|$; hence $n=2m+1$ with $m=\dim C$ (`Logical.length_eq`).
- `Logical`: for the decoder, $L=U^\dagger\sigma_{\mathrm{out}}U$ is $\pm P(y)$ and commutes with $\Pi$; $y$ is orthogonal to $C$ (otherwise $\Pi L\Pi=-\Pi L\Pi$ would force $\Pi=0$), $y\notin C$ (otherwise $\sigma_{\mathrm{out}}$ would act as a scalar on the decoded codespace, which a trace rules out), so $y$ has norm one.
- `Extend`: $D=\{(a,ay+c):a\in\mathbb F_4,\ c\in C\}$ on $n+1$ sites, with the new site as root, is self-dual, and $3A+sB=3(A(t)+sB_1(t))$ with $B_1(t)=\sum_{c\in C}(-t^2)^{\lfloor\mathrm{wt}(y+c)/2\rfloor}$.
- `Trace`, `Reduced`: $\operatorname{tr}(\Pi\rho_t^{\otimes n})=A(t)/|S|$ and $\operatorname{tr}(L\Pi\rho_t^{\otimes n})=\pm tB_1(t)/|S|$ (the phase of $P(y)P(c)$ is fixed by orthogonality), and the partial trace gives $\operatorname{tr}(\sigma\rho_{\mathrm{out}})=\pm tB_1(t)/A(t)$.
- `Positive`: $A(t)>0$ for $3t^2<1$, a strict form of the positivity already used in the code part.
- `Bound`: `Bound27.bound` applied to $D$ gives $|B_1(t)|\le A(t)$, which is the theorem.

**What is still outside Lean.** Nothing in the proof of `m3_bound`. What remains is the reading of its definitions against the problem, above, and the claims of the write-ups that go beyond this statement: that iterated rounds from $\epsilon_5$ cannot distill, and that the five-qubit code concatenated with itself attains equality at 25 inputs. (Equality for the five-qubit code itself is in Lean: `five_qubit_example`.) No human has reviewed the Lean statements.

**What the code part covers.** Everything from a self-dual code to $|B(t)|\le3A(t)$: the reduction by direct factors (induction on length), the weight-four components, the coset decomposition, both families of linear rows, the soundness of the certificate checker, every layout, the case trees at 26 and 28 sites, and the step from nonnegative Bernstein coefficients to the interval. It covers every length up to 28, so the bounds at 23 and 25 inputs as well.

## Checking

Lean 4.33.0 (elan reads `lean-toolchain`) and Mathlib v4.33.0.

```sh
cd lean27
lake exe cache get
gen/build_all.sh
lake env lean Audit.lean
```

[gen/build_all.sh](gen/build_all.sh) builds the 1,814 modules layer by layer, a few at a time, because Lake starts every ready module at once. Its layers list 1,713 of them; the other 101 come in as their dependencies. On the machine used here (128 cores) the build takes several hours; the largest system modules need about 34 GB of memory each, and the systems layer runs six at a time (change the numbers in the script to fit). The logs of the run here, on 23 December 2026, are in `data/build_<layer>.log`: none failed. The last layer, `qubit`, added on 24 December, builds the fifteen modules of `Bound27/Qubit` in about five minutes once `Final` is built (the largest needs about 13 GB). A plain `lake build` builds only `Bound27.Basic`.

`quaternary/` holds unchanged copies of the quaternary-code library that `Bound27` imports (namespace `Theory.HermitianCode`). It keeps the package name `A40` under which it was built and checked. Lake confirmed that the files published here reproduce, module for module, the build that passed.

## Modules

| Modules | Content |
| --- | --- |
| `Basic`, `MacWilliams`, `Positivity`, `Standard` | Self-dual codes, weights on groups of sites; the split MacWilliams identity (equality rows) and the pure-state tests (inequality rows). |
| `Check*`, `CheckSound*`, `Load`, `SysBound` | The packed-integer certificate checker and its soundness: a certificate that passes gives $L_{s,k}\ge0$ on every nonnegative solution of its system. |
| `Link*`, `Decomp`, `Filter`, `Parts*`, `Profiles*`, `Blocks*`, `Design*` | From a code to a solution of a system: coset decomposition, local coset profiles of the blocks and designs, filters and the cap. |
| `Factor*`, `Interval`, `Main` | Reduction by direct factors, the interval step, and the induction on length (`Main.main_of`). |
| `Tetrads*`, `Layout*`, `Small`, `Marked` | Weight-four components, layouts and direct coverage, every block marked, the lone $D_4$, small lengths and the tetrad-free case. |
| `SixWords`, `SixAux1`–`3`, `Tree`, `TreeAux1`–`8` | Where a weight-six word can meet a block and its normal forms; the case trees and their soundness. |
| `Assembly`, `Split`, `AllOf`, `Final` | One plan per length, and the final theorem for self-dual codes. |
| `Qubit/*` | The qubit statement (`Defs`), Pauli strings over $\mathbb F_4$, the reduction to a self-dual code, the traces, and `m3_bound` (`Bound`); the examples (`Example` for one qubit, `Singlet` for three, `FiveQubit` for the five-qubit code, with the circuit tools in `Circuit`). |
| `D23`, `D25`, `D27`, `Data` | The systems with their certificates, one module each. |
| `O23`, `O25`, `O27` | The same systems with the assumptions each is used under. |
| `DDes` | The designs of the tree nodes and their coset profiles, in chunks. |
| `E23`, `E25`, `E27`, `T25`, `T27` | Entry tables and the case trees at 26 and 28 sites. |
| `PSmall`, `P12`–`P28`, `Plan26`, `Plan28`, `K26`, `K28` | The plan for each even length; for 26 and 28 its checks are split into one module per batch of nodes. |

## Generated modules

The data modules are generated by the scripts in [gen/](gen) from the certificates and designs in `../research`, `../bound25` and `../bound27`: `export.py` and `export_any.py` (systems), `design_export.py` and `design_modules.py` (designs), `tree_export.py` and `lean_data.py` (trees), `assembly.py` (plans). The intermediate JSON files they write are not included; the generated Lean files are.
