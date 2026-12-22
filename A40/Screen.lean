import A40.Hull

/-! # Integer screening of four Walsh values

The faster screen is used only to discard quartets. An upper bound on
the error in each entry is sufficient even if rounding changes the order
of the four values.
-/
namespace A40.Hull

theorem approx17 : |45 - 17*Real.sqrt 7| < 23/1000 := by
  rw [abs_lt]
  have h : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 7
  constructor <;> nlinarith

theorem batch_prefilter {M L S M' L' S' δ : ℝ}
    (hl : M + 3*L ≤ S)
    (hm : 17*M ≤ M'+δ) (hn : L' ≤ 17*L+δ) (hs : S' ≤ 17*S+4*δ)
    (hf : 13*M'-3*L'+32*δ < 4*S') :
    14*M < 5*S ∧ 14*(M+L)-8*S-2*Real.sqrt 7*(M+3*L-S) < 0 := by
  have h : 13*M-3*L < 4*S := by linarith
  have h₀ : Real.sqrt 7 < 8/3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
  constructor
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr h₀.le) (sub_nonneg.mpr hl)]

#print axioms batch_prefilter
end A40.Hull
