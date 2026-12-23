# Lean proof of the one-output $M_3$ bound for self-dual codes of length at most 28

23 December 2026. This folder proves in Lean the code-theoretic part of the bound through 27 inputs ([23 inputs](../research/README.md), [25](../bound25/README.md), [27](../bound27/README.md)).

**Theorem** (`Bound27.bound` in [Final.lean](Bound27/Final.lean)). For every Hermitian self-dual code $D$ over $\mathbb F_4$ of length at most 28, every site `root` and either sign, `0 ≤ target D root (±1) t` whenever $7t^2\le1$.

```lean
theorem bound {ι : Type} [Fintype ι] [DecidableEq ι] (D : Code ι) [Fintype D]
    (hD : SelfDual D) (hN : Fintype.card ι ≤ 28) (root : ι) (sg : Bool) {t : ℝ}
    (ht : 7 * t ^ 2 ≤ 1) : 0 ≤ target D root (if sg then 1 else -1) t
```

Here `target D root s t` is the sum over the words $x\in D$ of $3(-t^2)^{\mathrm{wt}(x)/2}$ if $x$ vanishes at the root and $s(-t^2)^{\mathrm{wt}(x)/2-1}$ otherwise ([Factor.lean](Bound27/Factor.lean)). This is $3A(t)+sB(t)$ in the notation of Section 1 of the [23-input write-up](../research/README.md#1-the-output-coordinate), so the theorem says $|B(t)|\le3A(t)$. `SelfDual` ([Basic.lean](Bound27/Basic.lean)) means Hermitian self-orthogonal with twice the dimension equal to the length. `Code`, the field `Letter` (as `QuadraticAlgebra (ZMod 2) 1 1`), the Hermitian form and the weight come from [quaternary/math](quaternary/math/HermitianDimension.lean).

`Bound27.bound` depends only on `propext`, `Classical.choice` and `Quot.sound` ([Audit.lean](Audit.lean)). No module uses `sorry`, `native_decide`, `axiom`, `implemented_by` or `extern`. The certificates, designs and case trees are Lean data, checked by `decide +kernel`.

**What it covers.** Everything from a self-dual code to $|B(t)|\le3A(t)$: the reduction by direct factors (induction on length), the weight-four components, the coset decomposition, both families of linear rows, the soundness of the certificate checker, every layout, the case trees at 26 and 28 sites, and the step from nonnegative Bernstein coefficients to the interval. It covers every length up to 28, so the bounds at 23 and 25 inputs as well.

**What it does not cover.** The reduction from the qubit statement to self-dual codes: an $M_3$ code on $n$ inputs, postselected on its codespace and decoded by a Clifford, gives a self-dual code of length $n+1$ with the output as root, and the output Bloch coordinate is $|tB(t)/(3A(t))|$. That is Section 1 of the [23-input write-up](../research/README.md#1-the-output-coordinate), a written proof. No human has reviewed the Lean statements.

## Checking

Lean 4.33.0 (elan reads `lean-toolchain`) and Mathlib v4.33.0.

```sh
cd lean27
lake exe cache get
gen/build_all.sh
lake env lean Audit.lean
```

[gen/build_all.sh](gen/build_all.sh) builds the 1,799 modules layer by layer, a few at a time, because Lake starts every ready module at once. Its layers list 1,712 of them; the other 87 come in as their dependencies. On the machine used here (128 cores) it takes several hours; the largest system modules need about 34 GB of memory each, and the systems layer runs six at a time (change the numbers in the script to fit). The logs of the run here, on 23 December 2026, are in `data/build_<layer>.log`: none failed. A plain `lake build` builds only `Bound27.Basic`.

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
| `Assembly`, `Split`, `AllOf`, `Final` | One plan per length, and the final theorem. |
| `D23`, `D25`, `D27`, `Data` | The systems with their certificates, one module each. |
| `O23`, `O25`, `O27` | The same systems with the assumptions each is used under. |
| `DDes` | The designs of the tree nodes and their coset profiles, in chunks. |
| `E23`, `E25`, `E27`, `T25`, `T27` | Entry tables and the case trees at 26 and 28 sites. |
| `PSmall`, `P12`–`P28`, `Plan26`, `Plan28`, `K26`, `K28` | The plan for each even length; for 26 and 28 its checks are split into one module per batch of nodes. |

## Generated modules

The data modules are generated by the scripts in [gen/](gen) from the certificates and designs in `../research`, `../bound25` and `../bound27`: `export.py` and `export_any.py` (systems), `design_export.py` and `design_modules.py` (designs), `tree_export.py` and `lean_data.py` (trees), `assembly.py` (plans). The intermediate JSON files they write are not included; the generated Lean files are.
