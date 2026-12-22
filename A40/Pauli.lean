import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! # Single-qubit matrices for the threshold and its Pauli expansion -/

namespace A40.Qubit
noncomputable section

/-- The Pauli matrix `σx`. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σy`. -/
def σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli matrix `σz`. -/
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The matrix that belongs to the point `(x, y, z)`: one half of `1 + x σx + y σy + z σz`. -/
def ρ (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℂ) • (1 + (x:ℂ) • σx + (y:ℂ) • σy + (z:ℂ) • σz)

/-- The four entries of `ρ x y z`, written out. -/
theorem ρ_eq (x y z : ℝ) :
    ρ x y z = !![((1 + z) / 2 : ℂ), ((x - y * Complex.I) / 2 : ℂ);
                 ((x + y * Complex.I) / 2 : ℂ), ((1 - z) / 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ρ, σx, σy, σz] <;> ring

end
end A40.Qubit

namespace A40.Pauli
open Matrix Qubit
noncomputable section

/-- Matrices of one qubit. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The Pauli matrix `σx` squares to the identity. -/
theorem σx_mul_σx : σx * σx = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σx]

/-- The Pauli matrix `σy` squares to the identity. -/
theorem σy_mul_σy : σy * σy = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σy]

/-- The Pauli matrix `σz` squares to the identity. -/
theorem σz_mul_σz : σz * σz = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σz]

/-- `σx` is Hermitian. -/
theorem σx_conjTranspose : σxᴴ = σx := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σx]

/-- `σy` is Hermitian. -/
theorem σy_conjTranspose : σyᴴ = σy := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σy]

/-- `σz` is Hermitian. -/
theorem σz_conjTranspose : σzᴴ = σz := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σz]

/-- The three Pauli matrices as one family. -/
def pauli : Fin 3 → M2 := ![σx, σy, σz]

/-- The identity and the three Pauli matrices as one family. -/
def pauli4 : Fin 4 → M2 := ![1, σx, σy, σz]

/-- The first member of the family is the identity. -/
theorem pauli4_zero : pauli4 0 = 1 := rfl

/-- The other three members are the Pauli matrices. -/
theorem pauli4_succ (a : Fin 3) : pauli4 a.succ = pauli a := by
  fin_cases a <;> rfl

/-- Each Pauli matrix is Hermitian. -/
theorem pauli_conjTranspose (a : Fin 3) : (pauli a)ᴴ = pauli a := by
  fin_cases a
  · exact σx_conjTranspose
  · exact σy_conjTranspose
  · exact σz_conjTranspose

/-- Each Pauli matrix squares to the identity. -/
theorem pauli_mul_self (a : Fin 3) : pauli a * pauli a = 1 := by
  fin_cases a
  · exact σx_mul_σx
  · exact σy_mul_σy
  · exact σz_mul_σz

/-- The identity and the Pauli matrices are Hermitian. -/
theorem pauli4_conjTranspose (a : Fin 4) : (pauli4 a)ᴴ = pauli4 a := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
  · rw [pauli4_zero, Matrix.conjTranspose_one]
  · rw [pauli4_succ, pauli_conjTranspose]

end
end A40.Pauli
