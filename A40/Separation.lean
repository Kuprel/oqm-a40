import A40.Dominance

/-!
# A distance-only special case

If there are L nonzero entries across both retained rows, and distinct
entries refer to words differing in at least d bits, then
7 (L − 1)² ≤ 3ᵈ excludes strict improvement.
-/
open A40.ManyBitPauli
namespace A40.Dominance
noncomputable section
variable {m : ℕ}

def support (U : Register (m+1)) : Finset (Site m) :=
  Finset.univ.filter (fun i => row U i ≠ 0)

@[simp] theorem mem_support (U : Register (m+1)) (i) :
    i ∈ support U ↔ row U i ≠ 0 := by simp [support]

theorem level {d L : ℕ} (h : 7*L^2 ≤ 3^d) :
    (L : ℝ) * (Real.sqrt 7 * Real.sqrt ((1/3:ℝ)^d)) ≤ 1 := by
  have hl : (7:ℝ)*L^2 ≤ 3^d := by exact_mod_cast h
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sqrt_seven,Real.sq_sqrt (by positivity),div_pow,one_pow,one_pow]
  field_simp
  linarith

theorem separated {U : Register (m+1)} {d : ℕ}
    (sep : ∀ i ∈ support U, ∀ j ∈ support U, i ≠ j → d ≤ distance i.2 j.2)
    (size : 7*((support U).card - 1)^2 ≤ 3^d) : ¬ improves U := by
  apply no_gain
  intro i
  by_cases hi : i ∈ support U
  · have he : (∑ j, if i = j then 0 else weightOf U i j) =
        ∑ j ∈ (support U).erase i, weightOf U i j := by
      rw [← Finset.sum_filter_of_ne (s:=Finset.univ) (p:=fun j => j ∈ (support U).erase i)
        (f:=fun j => if i = j then 0 else weightOf U i j)]
      · simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
        exact Finset.sum_congr rfl fun _ hj => if_neg (Finset.mem_erase.mp hj).1.symm
      · intro j _ hj
        by_cases hij : i = j
        · simp [hij] at hj
        · refine Finset.mem_erase.mpr ⟨Ne.symm hij,(mem_support _ _).mpr ?_⟩
          intro h0
          simp [h0,weightOf] at hj
    rw [he]
    let c := Real.sqrt 7 * Real.sqrt ((1/3:ℝ)^d)
    have hle : ∀ j ∈ (support U).erase i, weightOf U i j ≤ c := by
      intro j hj
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      have h := sep i hi j hj hne.symm
      rw [weightOf,if_neg (not_or.mpr ⟨(mem_support _ _).mp hi,(mem_support _ _).mp hj⟩)]
      apply mul_le_mul _ _ (by unfold decay; positivity) (by positivity)
      · unfold factor
        split <;> nlinarith [sqrt_seven,Real.sqrt_nonneg 7]
      · exact Real.sqrt_le_sqrt (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    refine (Finset.sum_le_card_nsmul _ _ c hle).trans ?_
    rw [nsmul_eq_mul,Finset.card_erase_of_mem hi]
    exact level size
  · simp only [mem_support,not_ne_iff] at hi
    simp [weightOf,hi]

#print axioms separated
end
end A40.Dominance
