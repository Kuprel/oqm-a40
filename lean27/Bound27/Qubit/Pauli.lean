import Bound27.Qubit.Defs
import Bound27.Basic

/-!
# Pauli strings labelled by `𝔽₄`

The labels `I, X, Y, Z` are the letters `0, 1, ω, ω²` of `𝔽₄` (`Letter`, with `rot = ω`).
`P x` is the Pauli string of a word `x : Fin n → Letter`. Products of Pauli strings,
their traces, commutation (governed by the Hermitian form) and the cycle `X → Y → Z → X`
(multiplication by `ω`).
-/

namespace Bound27.Qubit
open Matrix Theory.HermitianCode Finset

noncomputable section

theorem letter_cases : ∀ a : Letter, a = 0 ∨ a = 1 ∨ a = rot ∨ a = rot ^ 2 := by
  decide +kernel

/-- The letter of a label: `I, X, Y, Z ↦ 0, 1, ω, ω²`. -/
def toL : Fin 4 → Letter := ![0, 1, rot, rot ^ 2]

/-- The label of a letter. -/
def fromL (a : Letter) : Fin 4 :=
  if a = 0 then 0 else if a = 1 then 1 else if a = rot then 2 else 3

theorem fromL_toL : ∀ a : Fin 4, fromL (toL a) = a := by decide +kernel
theorem toL_fromL : ∀ a : Letter, toL (fromL a) = a := by decide +kernel
theorem toL_cycle : ∀ a : Fin 4, toL (cycle a) = rot * toL a := by decide +kernel
theorem toL_eq_zero : ∀ a : Fin 4, toL a = 0 ↔ a = 0 := by decide +kernel

/-- The phase in `pauli a * pauli b = phF a b • pauli (a + b)`. -/
def phF : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, Complex.I, -Complex.I], ![1, -Complex.I, 1, Complex.I],
    ![1, Complex.I, -Complex.I, 1]]

/-- Addition of labels. -/
def addF : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

theorem addF_eq : ∀ a b : Letter, addF (fromL a) (fromL b) = fromL (a + b) := by decide +kernel

theorem pauli_mul_F (a b : Fin 4) : pauli a * pauli b = phF a b • pauli (addF a b) := by
  fin_cases a <;> fin_cases b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, phF, addF, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The one-qubit Pauli of a letter. -/
def P1 (a : Letter) : Mat2 := pauli (fromL a)

/-- The phase of a product of two one-qubit Paulis. -/
def ph (a b : Letter) : ℂ := phF (fromL a) (fromL b)

theorem P1_mul (a b : Letter) : P1 a * P1 b = ph a b • P1 (a + b) := by
  rw [P1, P1, pauli_mul_F, addF_eq]; rfl

theorem pauli_herm (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli, σX, σY, σZ]

theorem pauli_sq (a : Fin 4) : pauli a * pauli a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli_trace (a : Fin 4) : trace (pauli a) = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp [pauli, σX, σY, σZ, Matrix.trace_fin_two] <;> norm_num

theorem ρ_eq (t : ℝ) : ρ t = !![((1 + t) / 2 : ℂ), ((t - t * Complex.I) / 2 : ℂ);
    ((t + t * Complex.I) / 2 : ℂ), ((1 - t) / 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ρ, σX, σY, σZ] <;> ring

theorem pauli_rho (a : Fin 4) (t : ℝ) :
    trace (pauli a * ρ t) = if a = 0 then 1 else (t : ℂ) := by
  rw [ρ_eq]
  fin_cases a <;>
    simp [pauli, σX, σY, σZ, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem P1_herm (a : Letter) : (P1 a)ᴴ = P1 a := pauli_herm _
theorem P1_sq (a : Letter) : P1 a * P1 a = 1 := pauli_sq _

theorem fromL_eq_zero (a : Letter) : fromL a = 0 ↔ a = 0 := by
  rw [← toL_eq_zero, toL_fromL]

theorem P1_trace (a : Letter) : trace (P1 a) = if a = 0 then 2 else 0 := by
  rw [P1, pauli_trace]; simp only [fromL_eq_zero]

theorem P1_rho (a : Letter) (t : ℝ) : trace (P1 a * ρ t) = if a = 0 then 1 else (t : ℂ) := by
  rw [P1, pauli_rho]; simp only [fromL_eq_zero]

/-! ## The commutation sign -/

/-- `+1` or `-1` according to the trace `z + z²` of `z`. -/
def εZ (z : Letter) : ℤ := if z + z ^ 2 = 0 then 1 else -1

theorem εZ_add : ∀ a b : Letter, εZ (a + b) = εZ a * εZ b := by decide +kernel
theorem εZ_zero : εZ 0 = 1 := by decide +kernel
theorem εZ_sq : ∀ a : Letter, εZ a * εZ a = 1 := by decide +kernel
theorem εZ_cases : ∀ a : Letter, εZ a = 1 ∨ εZ a = -1 := by decide +kernel

/-- The commutation sign of two labels. -/
def εF : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

theorem εF_eq : ∀ a b : Letter, εZ (a ^ 2 * b) = εF (fromL a) (fromL b) := by decide +kernel

theorem phF_comm_F (a b : Fin 4) : phF b a = (εF a b : ℂ) * phF a b := by
  fin_cases a <;> fin_cases b <;> simp [phF, εF]

theorem ph_comm (a b : Letter) : ph b a = (εZ (a ^ 2 * b) : ℂ) * ph a b := by
  rw [εF_eq]; exact phF_comm_F _ _

end

end Bound27.Qubit
