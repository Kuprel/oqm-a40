import Bound27.Factor

/-!
# The success probability is positive

`wEval_pos`: for an isotropic code `F` and `3t² < 1`, `∑_{x ∈ F} (-t²)^{wt x / 2} > 0`.
This sharpens `Bound27.wEval_nonneg`: the same binomial mixture of diagonal entries of the
code projector, now with every weight positive, and the diagonal entries sum to `6^N > 0`.
-/

namespace Bound27.Qubit
open Theory.HermitianCode Finset

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The binomial mixture of diagonal entries, as in `wEval_nonneg`. -/
theorem expand_gen (F : Code ι) [Fintype F] (hF : Isotropic F) (q p : ℝ) (hq : 1 - 2 * q = p) :
    ∑ S : Finset ι, q ^ S.card * (1 - q) ^ (Fintype.card ι - S.card) * (diagonal F S : ℝ) =
      ∑ x : F, ((-1:ℝ) ^ (weight x.val / 2) * 3 ^ (Fintype.card ι - weight x.val / 2)) *
        p ^ (weight x.val) := by
  simp only [diagonal_eq hF, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hs := sum_subsets_sign (Theory.HermitianCode.supp x.val) q
  rw [hq] at hs
  rw [show weight x.val = (Theory.HermitianCode.supp x.val).card from rfl, ← hs, mul_sum]
  exact sum_congr rfl fun S _ => by ring

omit [DecidableEq ι] in
theorem weight_eq_zero_iff {x : ι → Letter} : weight x = 0 ↔ x = 0 := by
  classical
  constructor
  · intro h
    funext i
    by_contra hi
    have hi' : x i ≠ 0 := hi
    have : 0 < weight x := Finset.card_pos.mpr ⟨i, by simp [hi']⟩
    omega
  · rintro rfl
    simp [weight]

theorem diag_sum (F : Code ι) [Fintype F] (hF : Isotropic F) :
    ∑ S : Finset ι, (diagonal F S : ℝ) = 6 ^ Fintype.card ι := by
  have h := expand_gen F hF (1 / 2) 0 (by norm_num)
  have hw : ∀ S : Finset ι, (1 / 2 : ℝ) ^ S.card * (1 - 1 / 2) ^ (Fintype.card ι - S.card) =
      (1 / 2) ^ Fintype.card ι := by
    intro S
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
      Nat.add_sub_cancel' (card_le_univ S)]
  simp_rw [hw, ← mul_sum] at h
  rw [Fintype.sum_eq_single (0 : F)] at h
  · simp only [ZeroMemClass.coe_zero, weight_eq_zero_iff.mpr rfl, Nat.zero_div, pow_zero,
      Nat.sub_zero, one_mul, mul_one] at h
    have h6 : (6 : ℝ) ^ Fintype.card ι = 2 ^ Fintype.card ι * 3 ^ Fintype.card ι := by
      rw [← mul_pow]; norm_num
    rw [h6, ← h, ← mul_assoc, ← mul_pow]
    norm_num
  · intro x hx
    have : weight x.val ≠ 0 := fun h0 => hx (Subtype.ext (weight_eq_zero_iff.mp h0))
    rw [zero_pow this, mul_zero]

/-- **Positivity.** -/
theorem wEval_pos (F : Code ι) [Fintype F] (hF : Isotropic F) {t : ℝ} (ht : 3 * t ^ 2 < 1) :
    0 < wEval F t := by
  obtain ⟨p, hp0, hp1, hp2⟩ : ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ p ^ 2 = 3 * t ^ 2 :=
    ⟨Real.sqrt (3 * t ^ 2), Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).mpr (by linarith),
      Real.sq_sqrt (by positivity)⟩
  set q := (1 - p) / 2 with hqdef
  have hq0 : 0 < q := by rw [hqdef]; linarith
  have hq1 : 0 < 1 - q := by rw [hqdef]; linarith
  set m := min q (1 - q)
  have hm0 : 0 < m := lt_min hq0 hq1
  have hwS : ∀ S : Finset ι, m ^ Fintype.card ι ≤ q ^ S.card * (1 - q) ^ (Fintype.card ι - S.card) := by
    intro S
    have e : m ^ Fintype.card ι = m ^ S.card * m ^ (Fintype.card ι - S.card) := by
      rw [← pow_add, Nat.add_sub_cancel' (card_le_univ S)]
    rw [e]
    exact mul_le_mul (pow_le_pow_left₀ hm0.le (min_le_left _ _) _)
      (pow_le_pow_left₀ hm0.le (min_le_right _ _) _) (by positivity) (by positivity)
  have key : 0 < ∑ S : Finset ι, q ^ S.card * (1 - q) ^ (Fintype.card ι - S.card) *
      (diagonal F S : ℝ) := by
    have lower : m ^ Fintype.card ι * ∑ S : Finset ι, (diagonal F S : ℝ) ≤
        ∑ S : Finset ι, q ^ S.card * (1 - q) ^ (Fintype.card ι - S.card) * (diagonal F S : ℝ) := by
      rw [mul_sum]
      exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hwS S)
        (by exact_mod_cast diagonal_nonneg hF S)
    rw [diag_sum F hF] at lower
    exact lt_of_lt_of_le (by positivity) lower
  have expand := expand_gen F hF q p (by rw [hqdef]; ring)
  have each : ∀ x : F, ((-1:ℝ) ^ (weight x.val / 2) * 3 ^ (Fintype.card ι - weight x.val / 2))
      * p ^ (weight x.val) = 3 ^ Fintype.card ι * (-t^2)^(weight x.val / 2) := by
    intro x
    obtain ⟨w, hw⟩ : ∃ w, weight x.val = 2 * w := ⟨_, (even_weight hF x).symm⟩
    have hle : w ≤ Fintype.card ι := by have := weight_le x.val; omega
    rw [hw, Nat.mul_div_cancel_left w (by norm_num : 0 < 2), pow_mul, hp2]
    have e3 : (3:ℝ) ^ Fintype.card ι = 3 ^ (Fintype.card ι - w) * 3 ^ w := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [e3, mul_pow, neg_pow]
    ring
  rw [expand, sum_congr rfl fun x _ => each x, ← mul_sum] at key
  exact pos_of_mul_pos_right key (by positivity)

end

end Bound27.Qubit
