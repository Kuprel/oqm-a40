import Bound27.TetradsStd

/-!
# The paired blocks `D_{2k}`

The words of `dCode k` take a common letter on each pair `{2p, 2p+1}`, and these
letters sum to zero.
-/

namespace Bound27
open Theory.HermitianCode Finset
set_option linter.unusedSectionVars false

/-- The indicator of pair `p`. -/
def pairInd (k p : ℕ) : Fin (2*k) → Letter := fun i => if i.val / 2 = p then 1 else 0

theorem dRow_eq {k j : ℕ} (hj : j ≠ 0) : dRow k j = pairInd k 0 + pairInd k j := by
  funext i
  simp only [dRow, pairInd, Pi.add_apply]
  have hj2 : (0:ℕ) ≠ j := Ne.symm hj
  by_cases h0 : i.val / 2 = 0
  · simp [h0, hj2]
  · by_cases hj' : i.val / 2 = j <;> simp [h0, hj', hj]

theorem dRow_mem {k j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ k - 1) : dRow k j ∈ dCode k :=
  Submodule.subset_span (by simp only [coe_image, coe_Icc, Set.mem_image, Set.mem_Icc];
                            exact ⟨j, ⟨h1, h2⟩, rfl⟩)

theorem pairInd_add_mem {k p q : ℕ} (hp : p < k) (hq : q < k) :
    pairInd k p + pairInd k q ∈ dCode k := by
  by_cases hpq : p = q
  · subst hpq; rw [add_self_fun]; exact (dCode k).zero_mem
  by_cases hp0 : p = 0
  · subst hp0; rw [← dRow_eq (Ne.symm hpq)]; exact dRow_mem (by omega) (by omega)
  by_cases hq0 : q = 0
  · subst hq0; rw [add_comm, ← dRow_eq hp0]; exact dRow_mem (by omega) (by omega)
  have h := (dCode k).add_mem (dRow_mem (k := k) (j := p) (by omega) (by omega))
    (dRow_mem (k := k) (j := q) (by omega) (by omega))
  rw [dRow_eq hp0, dRow_eq hq0] at h
  convert h using 1
  rw [show pairInd k 0 + pairInd k p + (pairInd k 0 + pairInd k q) =
    (pairInd k 0 + pairInd k 0) + (pairInd k p + pairInd k q) by abel, add_self_fun, zero_add]

end Bound27
