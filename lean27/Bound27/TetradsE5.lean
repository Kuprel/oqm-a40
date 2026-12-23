import Bound27.TetradsCases

/-!
# Two tetrads meeting in three sites generate `E₅`

The three ratios on the common sites are nonzero and sum to zero, so they are
`ρ, ωρ, ω²ρ` in some order. Ordering the common sites accordingly gives a monomial
image of the rows of `E₅`.
-/

namespace Bound27
open Theory.HermitianCode Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem vec5_inj {α : Type*} {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : Function.Injective ![a, b, c, d, e] := by
  simp only [Matrix.vecCons, Fin.cons_injective_iff, Set.mem_range, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ, IsEmpty.exists_iff, Matrix.vecEmpty, not_or, not_false_eq_true,
    and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, trivial, fun i => Fin.elim0 i⟩
  all_goals first | exact Ne.symm ‹_›

theorem ratio_cases : ∀ ρ1 ρ2 ρ3 : Letter, ρ1 ≠ 0 → ρ2 ≠ 0 → ρ3 ≠ 0 → ρ1 + ρ2 + ρ3 = 0 →
    (ρ2 = ofNat4 2 * ρ1 ∧ ρ3 = ofNat4 3 * ρ1) ∨ (ρ3 = ofNat4 2 * ρ1 ∧ ρ2 = ofNat4 3 * ρ1) := by
  decide +kernel

theorem e5r_table : e5r 0 = ![1,1,1,1,0] ∧ e5r 1 = ![0,1,ofNat4 2,ofNat4 3,1] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

theorem e5_core {u z : ι → Letter} (hu : u ∈ C) (hz : z ∈ C) {q o1 o2 o3 r : ι}
    (d01 : q ≠ o1) (d02 : q ≠ o2) (d03 : q ≠ o3) (d04 : q ≠ r) (d12 : o1 ≠ o2) (d13 : o1 ≠ o3)
    (d14 : o1 ≠ r) (d23 : o2 ≠ o3) (d24 : o2 ≠ r) (d34 : o3 ≠ r)
    (husupp : ∀ m, u m ≠ 0 → m = q ∨ m = o1 ∨ m = o2 ∨ m = o3)
    (hzsupp : ∀ m, z m ≠ 0 → m = o1 ∨ m = o2 ∨ m = o3 ∨ m = r)
    (huq : u q ≠ 0) (hu1 : u o1 ≠ 0) (hu2 : u o2 ≠ 0) (hu3 : u o3 ≠ 0) (hzr : z r ≠ 0)
    {ρ : Letter} (hρ : ρ ≠ 0)
    (h1 : z o1 = ρ * u o1) (h2 : z o2 = ofNat4 2 * ρ * u o2) (h3 : z o3 = ofNat4 3 * ρ * u o3) :
    ∃ e : Embed 5 ι, u ∈ e.image e5Code ∧ e.image e5Code ≤ C := by
  have hzq : z q = 0 := by
    by_contra h; rcases hzsupp q h with e | e | e | e <;> contradiction
  have hur : u r = 0 := by
    by_contra h
    rcases husupp r h with e | e | e | e
    · exact d04 e.symm
    · exact d14 e.symm
    · exact d24 e.symm
    · exact d34 e.symm
  have hscale : ∀ i, (![u q, u o1, u o2, u o3, ρ⁻¹ * z r] : Fin 5 → Letter) i ≠ 0 := by
    intro i; fin_cases i <;> simp [huq, hu1, hu2, hu3, hρ, hzr]
  obtain ⟨e, hes, hesc⟩ : ∃ e : Embed 5 ι, e.site = ![q, o1, o2, o3, r] ∧
      e.scale = ![u q, u o1, u o2, u o3, ρ⁻¹ * z r] :=
    ⟨⟨_, vec5_inj d01 d02 d03 d04 d12 d13 d14 d23 d24 d34, _, hscale⟩, rfl, rfl⟩
  have hoff : ∀ m, (∀ i, e.site i ≠ m) → m ≠ q ∧ m ≠ o1 ∧ m ≠ o2 ∧ m ≠ o3 ∧ m ≠ r := by
    intro m hm
    rw [hes] at hm
    exact ⟨fun h => hm 0 (by simp [h]), fun h => hm 1 (by simp [h]), fun h => hm 2 (by simp [h]),
      fun h => hm 3 (by simp [h]), fun h => hm 4 (by simp [h])⟩
  obtain ⟨t0, t1⟩ := e5r_table
  have hcc : ∀ w v : Letter, ρ⁻¹ * (w * ρ * v) = v * w := fun w v => by
    rw [show w * ρ * v = ρ * (v * w) by ring, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]
  have hc1 : ∀ v : Letter, ρ⁻¹ * (ρ * v) = v := fun v => by
    rw [← mul_assoc, inv_mul_cancel₀ hρ, one_mul]
  have r0 : e.toLin (e5r 0) = u := by
    apply e.toLin_eq_of
    · intro i; rw [hes, hesc, t0]; fin_cases i <;> simp [hur]
    · intro m hm
      obtain ⟨a1, a2, a3, a4, -⟩ := hoff m hm
      by_contra h
      rcases husupp m h with e | e | e | e <;> contradiction
  have r1 : e.toLin (e5r 1) = ρ⁻¹ • z := by
    apply e.toLin_eq_of
    · intro i
      rw [hes, hesc, t1]
      fin_cases i
      · simp [hzq]
      · simp [h1, hc1]
      · simp only [Fin.reduceFinMk, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
        rw [h2, hcc]
      · simp only [Fin.reduceFinMk, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
        rw [h3, hcc]
      · simp
    · intro m hm
      obtain ⟨-, a2, a3, a4, a5⟩ := hoff m hm
      have : z m = 0 := by
        by_contra h
        rcases hzsupp m h with e | e | e | e <;> contradiction
      simp [this]
  refine ⟨e, ?_, ?_⟩
  · rw [← r0]
    exact e.toLin_mem_image (by rw [e5Code_eq]; exact Submodule.subset_span ⟨0, rfl⟩)
  · rw [e5Code_eq]
    apply e.image_span_le
    intro b
    fin_cases b
    · simp only [Fin.zero_eta]; rw [r0]; exact hu
    · simp only [Fin.mk_one]; rw [r1]; exact C.smul_mem _ hz

/-- Two weight-four words meeting in three sites generate an image of `E₅`. -/
theorem e5_of_overlap (iso : Isotropic C) {u z : ι → Letter} (hu : u ∈ C) (hz : z ∈ C)
    (wu : weight u = 4) (wz : weight z = 4) (h3 : (ovl u z).card = 3) :
    ∃ e : Embed 5 ι, u ∈ e.image e5Code ∧ e.image e5Code ≤ C := by
  obtain ⟨o1, o2, o3, h12, h13, h23, hO⟩ := card_eq_three.mp h3
  have hmemO : ∀ m, m ∈ ovl u z ↔ u m ≠ 0 ∧ z m ≠ 0 := by intro m; simp [ovl]
  have ho1 := (hmemO o1).mp (by rw [hO]; simp)
  have ho2 := (hmemO o2).mp (by rw [hO]; simp)
  have ho3 := (hmemO o3).mp (by rw [hO]; simp)
  have hnotO : ∀ m, u m ≠ 0 → z m ≠ 0 → m = o1 ∨ m = o2 ∨ m = o3 := by
    intro m h1 h2
    have := (hmemO m).mpr ⟨h1, h2⟩
    rw [hO] at this
    simpa using this
  obtain ⟨q, huq, hq1, hq2, hq3, husupp⟩ := one_more wu h12 h13 h23 ho1.1 ho2.1 ho3.1
  obtain ⟨r, hzr, hr1, hr2, hr3, hzsupp⟩ := one_more wz h12 h13 h23 ho1.2 ho2.2 ho3.2
  have hzq : z q = 0 := by
    by_contra h; rcases hnotO q huq h with e | e | e <;> contradiction
  have hqr : q ≠ r := fun h => hzr (h ▸ hzq)
  have hsum : (u o1)^2 * z o1 + (u o2)^2 * z o2 + (u o3)^2 * z o3 = 0 := by
    have := iso u hu z hz
    rw [Theory.HermitianCode.inner, ← Finset.sum_subset (subset_univ {o1, o2, o3})] at this
    · rw [sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton] at this
      rw [← this]; ring
    · intro m _ hm
      by_cases hum : u m = 0
      · simp [hum]
      by_cases hzm : z m = 0
      · simp [hzm]
      exfalso; apply hm
      rcases hnotO m hum hzm with e | e | e <;> simp [e]
  have hne : ∀ m, u m ≠ 0 → z m ≠ 0 → (u m)^2 * z m ≠ 0 := fun m h1 h2 =>
    mul_ne_zero (letter_sq_ne _ h1) h2
  have hz' : ∀ m, u m ≠ 0 → z m = ((u m)^2 * z m) * u m := fun m h => by
    rw [mul_comm]; exact (letter_mul_sq _ _ h).symm
  rcases ratio_cases _ _ _ (hne _ ho1.1 ho1.2) (hne _ ho2.1 ho2.2) (hne _ ho3.1 ho3.2) hsum with
    ⟨e2, e3⟩ | ⟨e3, e2⟩
  · exact e5_core hu hz hq1 hq2 hq3 hqr h12 h13 (Ne.symm hr1) h23 (Ne.symm hr2) (Ne.symm hr3)
      (fun m hm => by rcases husupp m hm with e | e | e | e <;> tauto) hzsupp
      huq ho1.1 ho2.1 ho3.1 hzr (hne _ ho1.1 ho1.2)
      (hz' _ ho1.1) (by rw [hz' _ ho2.1, e2]) (by rw [hz' _ ho3.1, e3])
  · exact e5_core hu hz hq1 hq3 hq2 hqr h13 h12 (Ne.symm hr1) (Ne.symm h23) (Ne.symm hr3)
      (Ne.symm hr2)
      (fun m hm => by rcases husupp m hm with e | e | e | e <;> tauto)
      (fun m hm => by rcases hzsupp m hm with e | e | e | e <;> tauto)
      huq ho1.1 ho3.1 ho2.1 hzr (hne _ ho1.1 ho1.2)
      (hz' _ ho1.1) (by rw [hz' _ ho3.1, e3]) (by rw [hz' _ ho2.1, e2])

end

end Bound27
