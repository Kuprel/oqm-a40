import math.FourLetters

/-!
# The two-row representation over Eisenstein integers

The rows use a weighted inner product, with weight two on the second
coordinate. This clears square roots from the local multiplication table.
-/

namespace Theory.HermitianCode

def cell (x : Letter) (r s : Bool) : Eis :=
  match r,s with
  | false,false => value x
  | false,true => 2 * cross x
  | true,false => -star (cross x)
  | true,true => star (value x)

theorem cell_mul : ∀ x y : Letter, ∀ r s,
    (∑ b, cell x r b * cell y b s) = 3 * sign (x^2*y) * cell (x+y) r s := by
  decide +kernel

theorem cell_star : ∀ x : Letter, ∀ r s,
    (if r = true then (2:Eis) else 1) * cell x r s =
    sign (x^2*x) * ((if s = true then 2 else 1) * star (cell x s r)) := by
  decide +kernel

theorem cell_first : ∀ x : Letter, ∀ s,
    cell x false s = value x * ((if s = true then 2 else 1) *
      (if s = true then color x else 1)) := by
  decide +kernel

theorem cell_last : ∀ x : Letter, ∀ s,
    (if x ≠ 0 then color x else 1) * cell x (decide (x ≠ 0)) s =
      value x * ((if s = true then -1 else 1) * (if s = true then color x else 1)) := by
  decide +kernel

theorem cell_diag : ∀ x : Letter, ∀ s,
    cell x s s = value x * (if s = true ∧ x ≠ 0 then -1 else 1) := by
  decide +kernel

theorem cell_rotate : ∀ x : Letter, ∀ r,
    cell (rot*x) r false = (if r = true then ζ^2 else 1) * cell x r false := by
  decide +kernel

theorem color_zero : color 0 = 0 := by decide +kernel
theorem color_rot : ∀ x, color (rot*x) = ζ * color x := by decide +kernel
theorem color_conj : ∀ x, x ≠ 0 → color x * star (color x) = 1 := by decide +kernel

end Theory.HermitianCode
