import Bound27.SixAux1

/-!
# Least words of the cosets of `E₇`

The finite part of Facts 2 and 3 for `E₇`: a word orthogonal to `E₇` of weight between
one and five and of least weight in its coset is `a • σ (0, 0, 1, 0, 1, 1, 0)` for a
permutation symmetry `σ` of `E₇` and a scalar `a` (`sxE7_key`, checked by the kernel on the
256 words orthogonal to `E₇`).
-/

namespace Bound27
open Theory.HermitianCode

def sxE7 : List SxEntry := [
  ([0, 1, 2, 3, 4, 5, 6], [1, 1, 1, 1, 1, 1, 1], [0, 0, 1, 0, 1, 1, 0]),
  ([0, 1, 2, 4, 3, 6, 5], [1, 1, 1, 1, 1, 1, 1], [0, 0, 1, 0, 1, 1, 0]),
  ([0, 1, 2, 3, 4, 5, 6], [2, 2, 2, 2, 2, 2, 2], [0, 0, 1, 0, 1, 1, 0]),
  ([0, 1, 2, 4, 3, 6, 5], [2, 2, 2, 2, 2, 2, 2], [0, 0, 1, 0, 1, 1, 0]),
  ([0, 1, 2, 3, 4, 5, 6], [3, 3, 3, 3, 3, 3, 3], [0, 0, 1, 0, 1, 1, 0]),
  ([0, 1, 2, 4, 3, 6, 5], [3, 3, 3, 3, 3, 3, 3], [0, 0, 1, 0, 1, 1, 0]),
  ([0, 2, 1, 3, 4, 6, 5], [1, 1, 1, 1, 1, 1, 1], [0, 0, 1, 0, 1, 1, 0]),
  ([0, 2, 1, 4, 3, 5, 6], [1, 1, 1, 1, 1, 1, 1], [0, 0, 1, 0, 1, 1, 0]),
  ([0, 2, 1, 3, 4, 6, 5], [2, 2, 2, 2, 2, 2, 2], [0, 0, 1, 0, 1, 1, 0]),
  ([0, 2, 1, 4, 3, 5, 6], [2, 2, 2, 2, 2, 2, 2], [0, 0, 1, 0, 1, 1, 0]),
  ([0, 2, 1, 3, 4, 6, 5], [3, 3, 3, 3, 3, 3, 3], [0, 0, 1, 0, 1, 1, 0]),
  ([0, 2, 1, 4, 3, 5, 6], [3, 3, 3, 3, 3, 3, 3], [0, 0, 1, 0, 1, 1, 0]),
  ([1, 2, 0, 3, 5, 6, 4], [1, 1, 1, 1, 1, 1, 1], [0, 0, 1, 0, 1, 1, 0]),
  ([1, 2, 0, 5, 3, 4, 6], [1, 1, 1, 1, 1, 1, 1], [0, 0, 1, 0, 1, 1, 0]),
  ([3, 4, 0, 5, 1, 2, 6], [1, 1, 1, 1, 1, 1, 1], [0, 0, 1, 0, 1, 1, 0]),
  ([1, 2, 0, 3, 5, 6, 4], [2, 2, 2, 2, 2, 2, 2], [0, 0, 1, 0, 1, 1, 0]),
  ([1, 2, 0, 5, 3, 4, 6], [2, 2, 2, 2, 2, 2, 2], [0, 0, 1, 0, 1, 1, 0]),
  ([3, 4, 0, 5, 1, 2, 6], [2, 2, 2, 2, 2, 2, 2], [0, 0, 1, 0, 1, 1, 0]),
  ([1, 2, 0, 3, 5, 6, 4], [3, 3, 3, 3, 3, 3, 3], [0, 0, 1, 0, 1, 1, 0]),
  ([1, 2, 0, 5, 3, 4, 6], [3, 3, 3, 3, 3, 3, 3], [0, 0, 1, 0, 1, 1, 0]),
  ([3, 4, 0, 5, 1, 2, 6], [3, 3, 3, 3, 3, 3, 3], [0, 0, 1, 0, 1, 1, 0])]

theorem sxE7_ok : ∀ m ∈ sxE7, sxValid 7 m ∧ ∀ b : Fin 3, sxMap m (e7r b) ∈ list7 := by
  decide +kernel

/-- The words orthogonal to `E₇`, by their entries at sites `2, 4, 5, 6`. -/
def sxE7v (c e f g : Letter) : Fin 7 → Letter :=
  ![c + e + g, c + f + g, c, e + f + g, e, f, g]

theorem sxE7_key : ∀ c e f g : Letter,
    1 ≤ weight (sxE7v c e f g) → weight (sxE7v c e f g) ≤ 5 →
    (∀ a b d : Letter, weight (sxE7v c e f g) ≤
      weight (sxE7v c e f g + (a • r7 0 + b • r7 1 + d • r7 2))) →
    ∃ m ∈ sxE7, ∀ j, sxE7v c e f g (sxSite m j) = sxScale m j * sxRep m j := by
  decide +kernel

theorem sxE7_param {v : Fin 7 → Letter} (hv : Orth e7Code v) :
    v = sxE7v (v 2) (v 4) (v 5) (v 6) := by
  have h0 := hv (r7 0) ((mem_list7 _).mpr (by decide))
  have h1 := hv (r7 1) ((mem_list7 _).mpr (by decide))
  have h2 := hv (r7 2) ((mem_list7 _).mpr (by decide))
  have i0 : inner (r7 0) v = v 0 + v 2 + v 4 + v 6 := by
    simp only [Theory.HermitianCode.inner, Fin.sum_univ_seven]; simp [r7]
  have i1 : inner (r7 1) v = v 1 + v 2 + v 5 + v 6 := by
    simp only [Theory.HermitianCode.inner, Fin.sum_univ_seven]; simp [r7]
  have i2 : inner (r7 2) v = v 3 + v 4 + v 5 + v 6 := by
    simp only [Theory.HermitianCode.inner, Fin.sum_univ_seven]; simp [r7]
  rw [i0] at h0
  rw [i1] at h1
  rw [i2] at h2
  have e0 : v 0 = v 2 + v 4 + v 6 := eq_of_add_eq_zero' (by rw [← h0]; ring)
  have e1 : v 1 = v 2 + v 5 + v 6 := eq_of_add_eq_zero' (by rw [← h1]; ring)
  have e3 : v 3 = v 4 + v 5 + v 6 := eq_of_add_eq_zero' (by rw [← h2]; ring)
  funext i
  fin_cases i <;> simp [sxE7v, e0, e1, e3]

theorem sxE7_nf {y : Fin 7 → Letter} (hy : Orth e7Code y) (h1 : 1 ≤ weight y)
    (h5 : weight y ≤ 5) (hl : ∀ u ∈ e7Code, weight y ≤ weight (y + u)) :
    ∃ m ∈ sxE7, ∃ f : Embed 7 (Fin 7), f.image e7Code ≤ e7Code ∧
      ∀ j, y (f.site j) = f.scale j * sxL (m.2.2.getD j.val 0) := by
  refine sx_witness (fun m hm => (sxE7_ok m hm).1) (fun m hm => ?_) ?_
  · rw [e7Code_eq]
    exact Embed.image_span_le _ fun b => by
      rw [← e7Code_eq, mem_list7, sxE_toLin]; exact (sxE7_ok m hm).2 b
  · obtain ⟨c, e, f, g, rfl⟩ : ∃ c e f g, y = sxE7v c e f g := ⟨_, _, _, _, sxE7_param hy⟩
    exact sxE7_key c e f g h1 h5 fun a b d => hl _ ((mem_list7 _).mpr
      (List.mem_map.mpr ⟨(a, b, d), List.mem_product.mpr
        ⟨mem_letters a, List.mem_product.mpr ⟨mem_letters b, mem_letters d⟩⟩, rfl⟩))

end Bound27
