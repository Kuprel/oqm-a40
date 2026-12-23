import Bound27.TetradsBasic

/-!
# Facts about the standard blocks `E₅` and `E₇`

Their rows, isotropy, dimension and the distance of their duals.
-/

namespace Bound27
open Theory.HermitianCode Finset
set_option linter.unusedSectionVars false

theorem inner_single_right {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Letter) (i : ι)
    (c : Letter) : inner x (Pi.single i c) = (x i)^2 * c := by
  rw [Theory.HermitianCode.inner, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- A word of weight one is a single letter. -/
theorem weight_one {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → Letter} (h : weight v = 1) :
    ∃ i, v i ≠ 0 ∧ v = Pi.single i (v i) := by
  rw [weight_eq] at h
  obtain ⟨i, hi⟩ := card_eq_one.mp h
  have hvi : v i ≠ 0 := mem_supp.mp (hi ▸ mem_singleton_self i)
  refine ⟨i, hvi, funext fun m => ?_⟩
  by_cases hm : m = i
  · subst hm; simp
  · rw [Pi.single_eq_of_ne hm]
    by_contra hv
    have : m ∈ supp v := mem_supp.mpr hv
    rw [hi, mem_singleton] at this
    exact hm this

/-- A word of weight two is a sum of two single letters. -/
theorem weight_two {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → Letter} (h : weight v = 2) :
    ∃ i j, i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0 ∧ v = Pi.single i (v i) + Pi.single j (v j) := by
  rw [weight_eq] at h
  obtain ⟨i, j, hij, hs⟩ := card_eq_two.mp h
  have hvi : v i ≠ 0 := mem_supp.mp (hs ▸ by simp)
  have hvj : v j ≠ 0 := mem_supp.mp (hs ▸ by simp)
  refine ⟨i, j, hij, hvi, hvj, funext fun m => ?_⟩
  by_cases hm : m = i
  · subst hm; simp [Pi.single_eq_of_ne hij]
  by_cases hm' : m = j
  · subst hm'; simp [Pi.single_eq_of_ne hm]
  rw [Pi.add_apply, Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hm', add_zero]
  by_contra hv
  have : m ∈ supp v := mem_supp.mpr hv
  rw [hs] at this
  simp [hm, hm'] at this

/-- A finite criterion for the dual of a span of rows to have no word of weight one or two. -/
theorem sep_of_rows {n r : ℕ} (rows : Fin r → Fin n → Letter)
    (h1 : ∀ i, ∃ b, rows b i ≠ 0)
    (h2 : ∀ i j, i ≠ j → ∀ a c : Letter, a ≠ 0 → c ≠ 0 →
      ∃ b, (rows b i)^2 * a + (rows b j)^2 * c ≠ 0)
    (v : Fin n → Letter)
    (orth : ∀ u ∈ Submodule.span Letter (Set.range rows), inner u v = 0) :
    weight v ≠ 1 ∧ weight v ≠ 2 := by
  have hr : ∀ b, inner (rows b) v = 0 := fun b => orth _ (Submodule.subset_span ⟨b, rfl⟩)
  constructor
  · intro hw
    obtain ⟨i, hvi, hv⟩ := weight_one hw
    obtain ⟨b, hb⟩ := h1 i
    have := hr b
    rw [hv, inner_single_right] at this
    exact mul_ne_zero (letter_sq_ne _ hb) hvi this
  · intro hw
    obtain ⟨i, j, hij, hvi, hvj, hv⟩ := weight_two hw
    obtain ⟨b, hb⟩ := h2 i j hij _ _ hvi hvj
    have := hr b
    rw [hv, hin_add_right, inner_single_right, inner_single_right] at this
    exact hb this

/-! ## `E₅` -/

def e5r : Fin 2 → Fin 5 → Letter := ![fun i => ofNat4 (![1,1,1,1,0] i), fun i => ofNat4 (![0,1,2,3,1] i)]

theorem e5Code_eq : e5Code = Submodule.span Letter (Set.range e5r) := by
  rw [e5Code]
  congr 1
  ext x
  simp [e5Rows, e5r, or_comm]

theorem e5r_iso : ∀ b b' : Fin 2, inner (e5r b) (e5r b') = 0 := by decide +kernel

theorem e5Code_iso : Isotropic e5Code := by
  rw [e5Code_eq]
  apply isotropic_span
  rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩
  exact e5r_iso b b'

theorem e5r_indep : LinearIndependent Letter e5r := by
  rw [Fintype.linearIndependent_iff]
  have h : ∀ a b : Letter, a • e5r 0 + b • e5r 1 = 0 → a = 0 ∧ b = 0 := by decide +kernel
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have := h _ _ hg
  fin_cases i
  · exact this.1
  · exact this.2

theorem e5Code_finrank : Module.finrank Letter e5Code = 2 := by
  rw [e5Code_eq, finrank_span_eq_card e5r_indep, Fintype.card_fin]

theorem e5_sep (v : Fin 5 → Letter) (orth : ∀ u ∈ e5Code, inner u v = 0) :
    weight v ≠ 1 ∧ weight v ≠ 2 := by
  rw [e5Code_eq] at orth
  refine sep_of_rows e5r ?_ ?_ v orth
  · decide +kernel
  · decide +kernel

/-! ## `E₇` -/

def e7r : Fin 3 → Fin 7 → Letter :=
  fun b i => if ((i.val + 1) >>> b.val) % 2 = 1 then 1 else 0

theorem e7Code_eq : e7Code = Submodule.span Letter (Set.range e7r) := by
  rw [e7Code]
  congr 1
  ext x
  simp only [e7Rows, List.mem_map, List.mem_range, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact ⟨⟨b, hb⟩, rfl⟩
  · rintro ⟨b, rfl⟩; exact ⟨b.val, b.isLt, rfl⟩

theorem e7r_iso : ∀ b b' : Fin 3, inner (e7r b) (e7r b') = 0 := by decide +kernel

theorem e7Code_iso : Isotropic e7Code := by
  rw [e7Code_eq]
  apply isotropic_span
  rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩
  exact e7r_iso b b'

theorem e7r_indep : LinearIndependent Letter e7r := by
  rw [Fintype.linearIndependent_iff]
  have h : ∀ a b c : Letter, a • e7r 0 + b • e7r 1 + c • e7r 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    decide +kernel
  intro g hg i
  rw [Fin.sum_univ_three] at hg
  have := h _ _ _ hg
  fin_cases i
  · exact this.1
  · exact this.2.1
  · exact this.2.2

theorem e7Code_finrank : Module.finrank Letter e7Code = 3 := by
  rw [e7Code_eq, finrank_span_eq_card e7r_indep, Fintype.card_fin]

theorem e7_sep (v : Fin 7 → Letter) (orth : ∀ u ∈ e7Code, inner u v = 0) :
    weight v ≠ 1 ∧ weight v ≠ 2 := by
  rw [e7Code_eq] at orth
  refine sep_of_rows e7r ?_ ?_ v orth
  · decide +kernel
  · decide +kernel

end Bound27
