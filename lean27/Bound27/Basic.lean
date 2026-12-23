import math.CodeDiagonals
import math.SignedSpectrum

/-!
# Shared definitions for the 27-input bound

A code is an `𝔽₄`-linear subspace of `ι → Letter` (`Theory.HermitianCode.Code`).
`inner x y = ∑ i, (x i)^2 * y i` is the Hermitian form and `Isotropic C`
says it vanishes on `C`. A self-dual code is isotropic of half dimension.

A grouping `g : ι → Fin b` splits the sites into `b` groups. The split
weight of a word records its number of nonzero entries in every group.
-/

namespace Bound27
open Theory.HermitianCode Finset

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of nonzero entries of `x` inside `S`. -/
def wtOn (S : Finset ι) (x : ι → Letter) : ℕ := (S.filter fun i => x i ≠ 0).card

/-- A Hermitian self-dual code: isotropic, of half the length in dimension. -/
structure SelfDual (C : Code ι) : Prop where
  iso : Isotropic C
  half : 2 * Module.finrank Letter C = Fintype.card ι

/-- The sites of group `i`. -/
def group {b : ℕ} (g : ι → Fin b) (i : Fin b) : Finset ι := univ.filter (g · = i)

/-- The split weight of `x`: its number of nonzero entries in each group. -/
def profile {b : ℕ} (g : ι → Fin b) (x : ι → Letter) : Fin b → ℕ :=
  fun i => wtOn (group g i) x

/-- Number of words of `C` with split weight `w`. -/
noncomputable def splitCount {b : ℕ} (C : Code ι) (g : ι → Fin b) (w : Fin b → ℕ) : ℕ :=
  by classical exact (univ.filter fun x : C => profile g x.val = w).card

end

/-- Quaternary Krawtchouk number: the coefficient of `z^j` in `(1-z)^w (1+3z)^(n-w)`. -/
def kraw4 (n w j : ℕ) : ℤ :=
  ∑ a ∈ range (j+1), (-1)^a * 3^(j-a) * ((w.choose a : ℤ) * (n-w).choose (j-a))

/-! The binary Krawtchouk number is `Theory.HermitianCode.kraw n w r`, the
coefficient of `z^r` in `(1-z)^w (1+z)^(n-w)`. -/

end Bound27
