import math.FourLetters

/-!
# The contraction on a pair of coordinates

Each identity is a finite equality in the Eisenstein integers. Factors
of three clear the denominators of the local amplitudes.
-/

namespace Theory.HermitianCode

def entry (x u y : Letter) : Eis :=
  sign (x^2*u + (x+u)^2*y + y^2*y) * value (x+u+y)

set_option maxHeartbeats 1200000 in
theorem singleton_identity : ∀ x y,
    3 * entry x 0 y = value x * star (value y) + 2 * (cross x * star (cross y)) := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair_identity : ∀ a b c d,
    9 * (∑ u : Letter, entry a u b * entry c u d) =
      4 * (bracket a c * star (bracket b d)) := by
  decide +kernel

end Theory.HermitianCode
