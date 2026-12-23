import math.EisensteinSums

/-! # Bounding character sums by the number of repeated restrictions -/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical
open Finset

variable {α β : Type*} [Fintype β] [DecidableEq β]

theorem color_mul : ∀ a b, color (a*b) = color a * color b := by decide +kernel

theorem color_trace : ∀ a b,
    real2 (color a * star (color b)) = if a = 0 ∨ b = 0 then 0
      else if a = b then 2 else -1 := by decide +kernel

omit [DecidableEq β] in
theorem colored_bound (f : β → Letter) (w : β → ℤ) (hw : ∀ i, 0 ≤ w i)
    (n : ℕ) (hn : ∀ i, #(univ.filter fun j => f i ≠ 0 ∧ f i = f j) ≤ n) :
    (∑ i, (w i : Eis) * color (f i)).norm ≤
      n * ∑ i, if f i ≠ 0 then w i ^ 2 else 0 := by
  let e (i j : β) : ℤ := if f i ≠ 0 ∧ f i = f j then w i ^ 2 else 0
  have one (i j : β) :
      real2 (w i * color (f i) * star ((w j : Eis) * color (f j))) ≤ e i j + e j i := by
    rw [show (w i : Eis)*color (f i)*star ((w j : Eis)*color (f j)) =
        ((w i * w j : ℤ) : Eis) * (color (f i)*star (color (f j))) by simp [star_mul]; ring,
      real2_mul_cast,color_trace]
    by_cases hi : f i = 0
    · simp [e,hi]
    by_cases hj : f j = 0
    · simp [e,hj,hi]
    by_cases eq : f i = f j
    · simp [e,eq,hj]; nlinarith [sq_nonneg (w i - w j)]
    · simp [e,hi,hj,eq,Ne.symm eq,mul_nonneg (hw i) (hw j)]
  have bound : (∑ i, ∑ j, e i j) ≤ (n:ℤ) *
      ∑ i, if f i ≠ 0 then w i ^ 2 else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f i = 0
    · simp [e,hi]
    rw [if_pos hi]
    unfold e
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn i) (sq_nonneg _)
  have s := sum_le_sum (s:=(univ : Finset β)) fun i _ =>
    sum_le_sum (s:=(univ : Finset β)) fun j _ => one i j
  simp only [sum_add_distrib] at s
  rw [show (∑ i, ∑ j, e j i) = ∑ i, ∑ j, e i j from sum_comm] at s
  rw [← mul_le_mul_iff_right₀ (show (0:ℤ) < 2 by decide),norm_sum_expansion]
  linarith

theorem collision_square (s : Finset α) (g : α → β) (p : β → Prop) [DecidablePred p] :
    (∑ i ∈ s, ∑ j ∈ s, if p (g i) ∧ g i = g j then (1:ℤ) else 0) =
    ∑ b, if p b then (#(s.filter fun i => g i = b) : ℤ)^2 else 0 := by
  have maps : ∀ i ∈ s, g i ∈ (univ : Finset β) := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun b _ => ?_
  by_cases pb : p b
  · rw [if_pos pb,sq,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun i hi => ?_
    simp only [(mem_filter.mp hi).2, pb, true_and, eq_comm (a:=b),← sum_filter]
    simp
  · rw [if_neg pb]
    exact sum_eq_zero fun i hi => by simp [(mem_filter.mp hi).2,pb]

theorem phase_collision (s : Finset α) (g : α → β) (f : β → Letter)
    (n : ℕ) (hn : ∀ i, #(univ.filter fun j => f i ≠ 0 ∧ f i = f j) ≤ n) :
    (∑ x ∈ s, color (f (g x))).norm ≤
      n * ∑ x ∈ s, ∑ y ∈ s, if f (g x) ≠ 0 ∧ g x = g y then (1:ℤ) else 0 := by
  let w (i : β) : ℤ := #(s.filter fun x => g x = i)
  have maps : ∀ i ∈ s, g i ∈ (univ : Finset β) := fun _ _ => mem_univ _
  rw [collision_square s g (fun i => f i ≠ 0),← sum_fiberwise_of_maps_to maps]
  have eq : (∑ b : β, ∑ x ∈ s.filter (fun i => g i = b), color (f (g x))) =
      ∑ i, (w i : Eis) * color (f i) := by
    refine sum_congr rfl fun b _ => ?_
    simp only [w,Int.cast_natCast,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [eq]
  exact colored_bound f w (by intro; unfold w; positivity) n hn

end
end Theory.HermitianCode
