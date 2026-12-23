import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# The four-letter alphabet and its characters

The two coefficient rings share a cube root of unity. Over the field of
four elements it rotates the nonzero letters. Over the integers it gives
the exact phases in the weight-enumerator identity.
-/

namespace Theory.HermitianCode

abbrev Letter := QuadraticAlgebra (ZMod 2) 1 1
abbrev Eis := QuadraticAlgebra ℤ (-1) (-1)

scoped instance noRoot : Fact (∀ r : ZMod 2, r^2 ≠ 1 + 1*r) := ⟨by decide +kernel⟩
scoped instance letters : Fintype Letter :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm

def rot : Letter := ⟨0,1⟩
def ζ : Eis := ⟨0,1⟩
def δ : Eis := ⟨1,2⟩

theorem letters_card : Fintype.card Letter = 4 := by decide +kernel
theorem rot_ne : rot ≠ 0 := by decide +kernel
theorem twice : ∀ a : Letter, a+a = 0 := by decide +kernel
theorem square_add : ∀ a b : Letter, (a+b)^2 = a^2+b^2 := by decide +kernel
theorem fourth : ∀ a : Letter, (a^2)^2 = a := by decide +kernel
theorem δ_sq : δ^2 = -3 := by decide +kernel
theorem ζ_cube : ζ^3 = 1 := by decide +kernel

/-- A nontrivial additive character. -/
def sign (x : Letter) : Eis := if x.re = 0 then 1 else -1

theorem sign_zero : sign 0 = 1 := by decide +kernel
theorem sign_add : ∀ a b : Letter, sign (a+b) = sign a * sign b := by decide +kernel
theorem sign_rot : sign (rot + rot^2) = -1 := by decide +kernel

/-- The multiplicative character sending the rotation to `ζ`. -/
def color (x : Letter) : Eis :=
  if x = 0 then 0 else if x = 1 then 1 else if x = rot then ζ else ζ^2

def value (x : Letter) : Eis := if x = 0 then 3 else δ
def cross (x : Letter) : Eis := value x * color x
def bracket (x y : Letter) := value x * cross y - cross x * value y

theorem value_rot : ∀ x, value (rot*x) = value x := by decide +kernel
theorem cross_rot : ∀ x, cross (rot*x) = ζ * cross x := by decide +kernel
theorem bracket_rot (x y : Letter) :
    bracket (rot*x) (rot*y) = ζ * bracket x y := by
  simp only [bracket,value_rot,cross_rot]
  ring

end Theory.HermitianCode
