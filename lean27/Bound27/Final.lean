import Bound27.PSmall
import Bound27.P12
import Bound27.P14
import Bound27.P16
import Bound27.P18
import Bound27.P20
import Bound27.P22
import Bound27.P24
import Bound27.P26
import Bound27.P28

/-!
# The bound through 27 inputs

For every Hermitian self-dual code `D` over `𝔽₄` of length at most 28 and every site
`root`, `3A(t) ± B(t) ≥ 0` whenever `7t² ≤ 1`, where `A` and `B` are the weight
enumerators of the words vanishing, resp. not vanishing, at the root (`target`).

A one-output `M₃` code on `n` inputs is such a code of length `n + 1` with its output
as the root, and `|B(t)| ≤ 3A(t)` says that the output Bloch coordinate is at most `|t|`.
That reduction is proved in `Bound27/Qubit`: `Bound27.Qubit.m3_bound` states the bound for
qubit codes and derives it from `bound` below.
-/

namespace Bound27
open Theory.HermitianCode

theorem small_all : ∀ N ≤ 10, SmallBound N := by
  intro N hN
  interval_cases N
  · exact small_zero
  · exact small_odd 1 rfl
  · exact PSmall.bound2
  · exact small_odd 3 rfl
  · exact PSmall.bound4
  · exact small_odd 5 rfl
  · exact PSmall.bound6
  · exact small_odd 7 rfl
  · exact PSmall.bound8
  · exact small_odd 9 rfl
  · exact PSmall.bound10

theorem reduced_all : ∀ N, 12 ≤ N → N ≤ 28 → ReducedBound N := by
  intro N h1 h2
  interval_cases N
  · exact P12.bound
  · exact reduced_odd 13 rfl
  · exact P14.bound
  · exact reduced_odd 15 rfl
  · exact P16.bound
  · exact reduced_odd 17 rfl
  · exact P18.bound
  · exact reduced_odd 19 rfl
  · exact P20.bound
  · exact reduced_odd 21 rfl
  · exact P22.bound
  · exact reduced_odd 23 rfl
  · exact P24.bound
  · exact reduced_odd 25 rfl
  · exact P26.bound
  · exact reduced_odd 27 rfl
  · exact P28.bound

/-- **The bound through 27 inputs.** -/
theorem bound {ι : Type} [Fintype ι] [DecidableEq ι] (D : Code ι) [Fintype D]
    (hD : SelfDual D) (hN : Fintype.card ι ≤ 28) (root : ι) (sg : Bool) {t : ℝ}
    (ht : 7 * t ^ 2 ≤ 1) : 0 ≤ target D root (if sg then 1 else -1) t :=
  main_of small_all reduced_all D hD hN root sg ht

end Bound27
