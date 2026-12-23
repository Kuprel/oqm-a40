import math.EisensteinArithmetic

/-! # Inner products and Cauchy–Schwarz over the Eisenstein integers -/

namespace Theory.HermitianCode
open Finset

/-- Twice the real part. -/
def real2 : Eis →+ ℤ where
  toFun z := 2*z.re - z.im
  map_zero' := by simp
  map_add' _ _ := by simp; ring

theorem real2_cast (n : ℤ) : real2 (n : Eis) = 2*n := by
  simp [real2]

theorem real2_star (x : Eis) : real2 (star x) = real2 x := by
  simp [real2]
  ring

theorem real2_mul_cast (n : ℤ) (z : Eis) : real2 (n * z) = n * real2 z := by
  simp [real2]
  ring

theorem norm_nonneg (z : Eis) : 0 ≤ z.norm := by
  rw [norm_formula,form]
  nlinarith [sq_nonneg z.re,sq_nonneg z.im,sq_nonneg (z.re-z.im)]

theorem real2_norm (z : Eis) : real2 (z * star z) = 2*z.norm := by
  rw [norm_eq,real2_cast]

theorem norm_as_sum (z w : Eis) :
    (z+w).norm = z.norm + w.norm + real2 (z * star w) := by
  simp [norm_formula,form,real2]
  ring

theorem norm_sub (z w : Eis) :
    (z-w).norm = z.norm + w.norm - real2 (z * star w) := by
  simp [norm_formula,form,real2]
  ring

variable {α : Type*}

theorem norm_sum_expansion (s : Finset α) (f : α → Eis) :
    2*(∑ i ∈ s, f i).norm =
      ∑ i ∈ s, ∑ j ∈ s, real2 (f i * star (f j)) := by
  rw [← real2_norm,star_sum,sum_mul,map_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum,map_sum]

theorem weighted_cs (s : Finset α) (w : α → ℤ) (f g : α → Eis)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, (w i : Eis) * (f i * star (g i))).norm ≤
      (∑ i ∈ s, w i * (f i).norm) * ∑ i ∈ s, w i * (g i).norm := by
  let a := ∑ i ∈ s, w i * (f i).norm
  let b := ∑ i ∈ s, w i * (g i).norm
  let v := ∑ i ∈ s, (w i : Eis) * (f i * star (g i))
  have ht : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      w i * w j * (f i * g j - f j * g i).norm :=
    sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (norm_nonneg _)
  have hu (i j : α) :
      w i * w j * (f i * g j - f j * g i).norm =
      (w i*(f i).norm) * (w j*(g j).norm) + (w i*(g i).norm) * (w j*(f j).norm)
      - real2 (((w i : Eis)*(f i*star (g i))) * star ((w j : Eis)*(f j*star (g j)))) := by
    rw [norm_sub,map_mul,map_mul]
    have hz : ((w i : Eis)*(f i*star (g i))) * star ((w j : Eis)*(f j*star (g j))) =
        (((w i * w j : ℤ) : Eis)) * (f i * g j * star (f j * g i)) := by
      simp [star_mul]; ring
    rw [hz,real2_mul_cast]
    ring
  simp only [hu,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul] at ht
  have h := norm_sum_expansion s (fun i => (w i : Eis) * (f i*star (g i)))
  change 2*v.norm = _ at h
  change 0 ≤ a*b + b*a - _ at ht
  change v.norm ≤ a*b
  linarith

theorem norm_sum_le (s : Finset α) (f : α → Eis) :
    (∑ i ∈ s, f i).norm ≤ (s.card : ℤ) * ∑ i ∈ s, (f i).norm := by
  simpa [QuadraticAlgebra.norm_one,mul_comm] using
    weighted_cs s (fun _ => 1) f (fun _ => 1) (by simp)

end Theory.HermitianCode
