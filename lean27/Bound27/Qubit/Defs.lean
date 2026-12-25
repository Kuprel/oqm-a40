import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# The qubit statement: definitions

Everything the final theorem (`Bound27.Qubit.m3_bound`) talks about, written with
complex matrices only. Nothing here mentions codes over `𝔽₄`.

* Operators on `n` qubits are complex matrices indexed by bit strings `Fin n → Fin 2`.
* The Pauli matrices `σX`, `σY`, `σZ`, labelled `1, 2, 3` (`0` is the identity), and
  Pauli strings, the tensor products of labelled Pauli matrices.
* A stabilizer group: a finite set of signed Pauli strings that contains `1`, is closed
  under products and does not contain `-1`. Its codespace is the common fixed space, its
  code projector is `|S|⁻¹ ∑_{g ∈ S} g`. An `[[n,1]]` code is one whose codespace has
  dimension two.
* The cyclic relabelling `X → Y → Z → X` of every qubit at once, and invariance of the
  signed stabilizer group under it.
* A Clifford unitary maps every Pauli string, by conjugation, to a Pauli string up to sign.
  It decodes the code to the qubit `out` if it maps the code projector to the projector
  onto states whose other qubits are all `|0⟩`.
* The input `ρ_t = ½(I + t(X + Y + Z))` on every qubit, postselection on the codespace,
  decoding, the reduced state of the output qubit (partial trace over the others) and its
  Bloch coordinates `tr(σ ρ_out)`.
-/

namespace Bound27.Qubit
open Matrix

noncomputable section

/-- Complex `2 × 2` matrices: operators on one qubit. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The Pauli matrix `X`. -/
def σX : Mat2 := !![0, 1; 1, 0]
/-- The Pauli matrix `Y`. -/
def σY : Mat2 := !![0, -Complex.I; Complex.I, 0]
/-- The Pauli matrix `Z`. -/
def σZ : Mat2 := !![1, 0; 0, -1]

/-- The labelled one-qubit Paulis: `0, 1, 2, 3` are `I, X, Y, Z`. -/
def pauli : Fin 4 → Mat2 := ![1, σX, σY, σZ]

/-- Operators on `n` qubits: complex matrices indexed by bit strings. -/
abbrev Op (n : ℕ) := Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ

variable {n : ℕ}

/-- The tensor product `A 0 ⊗ A 1 ⊗ ⋯ ⊗ A (n-1)`. -/
def tensor (A : Fin n → Mat2) : Op n := Matrix.of fun x y => ∏ k, A k (x k) (y k)

/-- The Pauli string with labels `s`: `pauli (s 0) ⊗ ⋯ ⊗ pauli (s (n-1))`. -/
def pauliString (s : Fin n → Fin 4) : Op n := tensor fun k => pauli (s k)

/-- `A` on the qubit `k` and the identity on the others. -/
def onQubit (k : Fin n) (A : Mat2) : Op n := tensor fun j => if j = k then A else 1

/-- The projector `|0⟩⟨0|` of one qubit. -/
def ket0bra0 : Mat2 := !![1, 0; 0, 0]

/-- A stabilizer group: a finite set of signed Pauli strings, containing the identity,
closed under products and not containing `-1`. (Such a set is automatically an abelian
group; this is the usual definition.) -/
structure Stabilizer (n : ℕ) where
  /-- The elements, as matrices. -/
  S : Finset (Op n)
  one_mem : 1 ∈ S
  mul_mem : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S
  signed_pauli : ∀ g ∈ S, ∃ s : Fin n → Fin 4, g = pauliString s ∨ g = -pauliString s
  neg_one_not_mem : (-1 : Op n) ∉ S

/-- The codespace: the vectors fixed by every element of the stabilizer group. -/
def codespace (G : Stabilizer n) : Submodule ℂ ((Fin n → Fin 2) → ℂ) where
  carrier := {ψ | ∀ g ∈ G.S, g *ᵥ ψ = ψ}
  add_mem' {a b} ha hb g hg := by rw [mulVec_add, ha g hg, hb g hg]
  zero_mem' g _ := mulVec_zero g
  smul_mem' c a ha g hg := by rw [mulVec_smul, ha g hg]

/-- The code projector `Π = |S|⁻¹ ∑_{g ∈ S} g`. -/
def projector (G : Stabilizer n) : Op n := ((G.S.card : ℂ)⁻¹) • ∑ g ∈ G.S, g

/-- The cyclic relabelling `I → I`, `X → Y`, `Y → Z`, `Z → X`. -/
def cycle : Fin 4 → Fin 4 := ![0, 2, 3, 1]

/-- The signed stabilizer group is invariant under the simultaneous cycle
`X → Y → Z → X` on every qubit. -/
def CycleInvariant (G : Stabilizer n) : Prop :=
  ∀ s : Fin n → Fin 4,
    (pauliString s ∈ G.S → pauliString (cycle ∘ s) ∈ G.S) ∧
    (-pauliString s ∈ G.S → -pauliString (cycle ∘ s) ∈ G.S)

/-- A Clifford unitary: unitary, and conjugation maps every Pauli string to a Pauli
string up to sign. -/
def IsClifford (U : Op n) : Prop :=
  Uᴴ * U = 1 ∧ ∀ s : Fin n → Fin 4, ∃ r : Fin n → Fin 4,
    U * pauliString s * Uᴴ = pauliString r ∨ U * pauliString s * Uᴴ = -pauliString r

/-- `U` decodes the code to the qubit `out`: it maps the code projector to the projector
onto the states whose qubits other than `out` are all `|0⟩`. -/
def Decodes (G : Stabilizer n) (U : Op n) (out : Fin n) : Prop :=
  U * projector G * Uᴴ = tensor fun k => if k = out then 1 else ket0bra0

/-- The input state `ρ_t = ½(I + t(X + Y + Z))`. -/
def ρ (t : ℝ) : Mat2 := (1 / 2 : ℂ) • (1 + (t : ℂ) • (σX + σY + σZ))

/-- `ρ_t` on each of the `n` qubits. -/
def input (n : ℕ) (t : ℝ) : Op n := tensor fun _ => ρ t

/-- The probability that the input passes the postselection: `tr(Π ρ_t^{⊗n})`. -/
def successProb (G : Stabilizer n) (t : ℝ) : ℂ := trace (projector G * input n t)

/-- The input postselected on the codespace: `Π ρ_t^{⊗n} Π / tr(Π ρ_t^{⊗n})`. -/
def postselected (G : Stabilizer n) (t : ℝ) : Op n :=
  (successProb G t)⁻¹ • (projector G * input n t * projector G)

/-- The reduced state of the qubit `k`: the partial trace over all the other qubits. -/
def reduced (k : Fin n) (M : Op n) : Mat2 := Matrix.of fun a b =>
  ∑ x : Fin n → Fin 2, if x k = 0 then M (Function.update x k a) (Function.update x k b) else 0

/-- The output: postselect, decode by `U`, keep the qubit `out`. -/
def output (G : Stabilizer n) (U : Op n) (out : Fin n) (t : ℝ) : Mat2 :=
  reduced out (U * postselected G t * Uᴴ)

end

end Bound27.Qubit
