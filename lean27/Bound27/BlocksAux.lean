import Bound27.Tetrads

/-!
# Facts about the standard blocks used by `Blocks`

An embedding preserves weights; a valid standard block is spanned by its weight-four
words; any two of its sites lie in a common weight-four word.
-/

namespace Bound27
open Theory.HermitianCode Finset
set_option linter.unusedSectionVars false

/-- A monomial embedding preserves weights. -/
theorem Embed.weight_toLin {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Embed n ι)
    (u : Fin n → Letter) : weight (e.toLin u) = weight u := by
  rw [e.weight_split, e.pull_toLin]
  have : e.outside (e.toLin u) = ∅ := by
    ext m
    simp only [Embed.outside, mem_filter, mem_univ, true_and]
    simp only [notMem_empty, iff_false, not_and]
    intro hm hs
    exact hm (e.toLin_off u hs)
  rw [this, card_empty, add_zero]

/-- Any two sites of `D_{2k}`, `k ≥ 2`, lie in a common weight-four word. -/
theorem dCode_pair_covered {k : ℕ} (hk : 2 ≤ k) (i j : Fin (2*k)) :
    ∃ u ∈ dCode k, weight u = 4 ∧ u i ≠ 0 ∧ u j ≠ 0 := by
  have key : ∀ p q : ℕ, p < k → q < k → p ≠ q → (i.val / 2 = p ∨ i.val / 2 = q) →
      (j.val / 2 = p ∨ j.val / 2 = q) → ∃ u ∈ dCode k, weight u = 4 ∧ u i ≠ 0 ∧ u j ≠ 0 := by
    intro p q hp hq hpq hi hj
    have h := dCode_weight_four.mpr ⟨p, q, hp, hq, hpq, 1, one_ne_zero, rfl⟩
    rw [one_smul] at h
    refine ⟨_, h.1, h.2, ?_, ?_⟩
    · simp only [Pi.add_apply, pairInd]
      rcases hi with hi | hi <;> simp [hi, hpq, Ne.symm hpq]
    · simp only [Pi.add_apply, pairInd]
      rcases hj with hj | hj <;> simp [hj, hpq, Ne.symm hpq]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val / 2 = j.val / 2
  · exact key (i.val / 2) (if i.val / 2 = 0 then 1 else 0) (by omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega) (Or.inl rfl) (Or.inl h.symm)
  · exact key (i.val / 2) (j.val / 2) (by omega) (by omega) h (Or.inl rfl) (Or.inr rfl)

theorem e5_pair_covered (i j : Fin 5) : ∃ u ∈ e5Code, weight u = 4 ∧ u i ≠ 0 ∧ u j ≠ 0 := by
  have h : ∀ i j : Fin 5, ∃ g : Fin 2 → Letter, weight (∑ b, g b • e5r b) = 4 ∧
      (∑ b, g b • e5r b) i ≠ 0 ∧ (∑ b, g b • e5r b) j ≠ 0 := by decide +kernel
  obtain ⟨g, hg⟩ := h i j
  refine ⟨_, ?_, hg⟩
  rw [e5Code_eq]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

theorem e7_pair_covered (i j : Fin 7) : ∃ u ∈ e7Code, weight u = 4 ∧ u i ≠ 0 ∧ u j ≠ 0 := by
  have h : ∀ i j : Fin 7, ∃ g : Fin 3 → Letter, weight (∑ b, g b • e7r b) = 4 ∧
      (∑ b, g b • e7r b) i ≠ 0 ∧ (∑ b, g b • e7r b) j ≠ 0 := by decide +kernel
  obtain ⟨g, hg⟩ := h i j
  refine ⟨_, ?_, hg⟩
  rw [e7Code_eq]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

/-- Any two sites of a valid standard block lie in a common weight-four word. -/
theorem BlockType.pair_covered (t : BlockType) (ht : t.Valid) (i j : Fin t.size) :
    ∃ u ∈ t.code, weight u = 4 ∧ u i ≠ 0 ∧ u j ≠ 0 := by
  cases t with
  | d k => exact dCode_pair_covered ht i j
  | e5 => exact e5_pair_covered i j
  | e7 => exact e7_pair_covered i j

/-- A valid standard block is spanned by its weight-four words. -/
theorem BlockType.span_four (t : BlockType) (ht : t.Valid) :
    t.code ≤ Submodule.span Letter {u | u ∈ t.code ∧ weight u = 4} := by
  cases t with
  | d k =>
    change dCode k ≤ Submodule.span Letter {u | u ∈ dCode k ∧ weight u = 4}
    conv_lhs => rw [dCode]
    refine Submodule.span_le.mpr fun u hu => Submodule.subset_span ?_
    simp only [coe_image, coe_Icc, Set.mem_image, Set.mem_Icc] at hu
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hu
    refine ⟨dRow_mem hj1 hj2, ?_⟩
    have hk : 2 ≤ k := ht
    rw [dRow_eq (by omega)]
    have := (dCode_weight_four (k := k).mpr
      ⟨0, j, by omega, by omega, by omega, 1, one_ne_zero, rfl⟩).2
    rwa [one_smul] at this
  | e5 =>
    change e5Code ≤ Submodule.span Letter {u | u ∈ e5Code ∧ weight u = 4}
    have hw : ∀ b, weight (e5r b) = 4 := by decide +kernel
    conv_lhs => rw [e5Code_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, rfl⟩
    exact Submodule.subset_span ⟨by rw [e5Code_eq]; exact Submodule.subset_span ⟨b, rfl⟩, hw b⟩
  | e7 =>
    change e7Code ≤ Submodule.span Letter {u | u ∈ e7Code ∧ weight u = 4}
    have hw : ∀ b, weight (e7r b) = 4 := by decide +kernel
    conv_lhs => rw [e7Code_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, rfl⟩
    exact Submodule.subset_span ⟨by rw [e7Code_eq]; exact Submodule.subset_span ⟨b, rfl⟩, hw b⟩

end Bound27
