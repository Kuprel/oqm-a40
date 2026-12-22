import A40.ManyBitPauli

/-! # The strict one-output test at the Bravyi–Kitaev threshold -/
open A40
open scoped Matrix Fin.CommRing
noncomputable section
namespace UnsolvedTargets

-- U1. The Bravyi-Kitaev threshold has the same Bloch coordinate 1/√7
-- on each axis. The output trace is the probability of postselection.
namespace Magic
open ManyBitPauli

/-- A Clifford unitary sends every Hermitian Pauli word to a signed Pauli word. -/
def clifford {n : ℕ} (U : Register n) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
  ∀ s : Labels n, ∃ r : Labels n,
    U * pauliString s * Uᴴ = pauliString r ∨ U * pauliString s * Uᴴ = -pauliString r

/-- Keep bit 0 and project all remaining bits onto the all-zero word.
The trace is the probability of this outcome. -/
def accepted {m : ℕ} (U : Register (m+1)) : BitMat :=
  let embed : Fin 2 → Bits (m+1) := fun b i => if i = 0 then b else 0
  let t := 1 / Real.sqrt 7
  let state := piKron (fun _ : Fin (m+1) => Qubit.ρ t t t)
  (U * state * Uᴴ).submatrix embed embed

end Magic

-- U1 magic-state-threshold
def magicStateThreshold : Prop :=
  ∃ m : ℕ, ∃ U : ManyBitPauli.Register (m+1), Magic.clifford U ∧
    let σ := Magic.accepted U
    let A := Qubit.σx + Qubit.σy + Qubit.σz
    0 < σ.trace.re ∧ 3 * σ.trace.re < Real.sqrt 7 * (A * σ).trace.re

end UnsolvedTargets
end
