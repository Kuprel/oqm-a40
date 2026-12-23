import Mathlib.Tactic

/-!
Copied from `from-mac/research/Interval.lean` (namespace changed).

The scalar implication in the M₃ bound. The two hypotheses on coefficients
are supplied by the separate split-enumerator argument and integer certificates.
Here A j counts weight 2j and B j counts weight 2j+1 outside the stabilizer.
-/
namespace Bound27.Interval
open Finset
noncomputable section

def coeff (m : ℕ) (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), if j ≤ k then p j * (m-j).choose (k-j) else 0

private theorem term (m j : ℕ) (hj : j ≤ m) (a x : ℝ) :
    (∑ k ∈ range (m+1), (if j ≤ k then a * (m-j).choose (k-j) else 0) *
      x^k * (1-x)^(m-k)) = a*x^j := by
  rw [show m+1 = j + (m-j+1) by omega, sum_range_add]
  have zero : (∑ k ∈ range j, (if j ≤ k then a * (m-j).choose (k-j) else 0) *
      x^k * (1-x)^(m-k)) = 0 := by
    exact sum_eq_zero fun k hk => by simp [not_le.mpr (mem_range.mp hk)]
  rw [zero, zero_add]
  calc
    _ = a*x^j * (x+(1-x))^(m-j) := by
      rw [add_pow, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [if_pos (Nat.le_add_right j i), Nat.add_sub_cancel_left, pow_add,
        ← Nat.sub_sub]
      ring
    _ = _ := by rw [show x+(1-x) = 1 by ring, one_pow, mul_one]

theorem nonneg (m : ℕ) (p : ℕ → ℝ) (good : ∀ k ≤ m, 0 ≤ coeff m p k)
    {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    0 ≤ ∑ j ∈ range (m+1), p j * x^j := by
  have h : 0 ≤ ∑ k ∈ range (m+1), coeff m p k * x^k * (1-x)^(m-k) :=
    sum_nonneg fun k hk => mul_nonneg
      (mul_nonneg (good k (Nat.le_of_lt_succ (mem_range.mp hk))) (pow_nonneg lo _))
      (pow_nonneg (sub_nonneg.mpr hi) _)
  simp only [coeff, sum_mul] at h
  rw [sum_comm] at h
  refine h.trans_eq (sum_congr rfl fun j hj => ?_)
  exact term m j (Nat.le_of_lt_succ (mem_range.mp hj)) (p j) x

def eval (m : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ j ∈ range (m+1), a j * (-t^2)^j

def poly (m : ℕ) (a b : ℕ → ℝ) (s : ℝ) (j : ℕ) :=
  (-1:ℝ)^j * 7^(m-j) * (3*a j+s*b j)

theorem rescale (m : ℕ) (a b : ℕ → ℝ) (s t : ℝ) :
    (∑ j ∈ range (m+1), poly m a b s j * (7*t^2)^j) =
      7^m * (3 * eval m a t + s * eval m b t) := by
  simp only [eval, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have e : (7:ℝ)^m = 7^(m-j)*7^j := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [poly, e, mul_pow, show -(t^2) = (-1:ℝ)*t^2 by ring, mul_pow]
  ring

/-- The best absolute logical Bloch coordinate is bounded by the input. -/
theorem no_increase (m : ℕ) (a b : ℕ → ℝ)
    (plus : ∀ k ≤ m, 0 ≤ coeff m (poly m a b 1) k)
    (minus : ∀ k ≤ m, 0 ≤ coeff m (poly m a b (-1)) k)
    {t : ℝ} (ht : 7*t^2 ≤ 1) (success : 0 < eval m a t) :
    |t * eval m b t / (3 * eval m a t)| ≤ |t| := by
  have p := nonneg m _ plus (by positivity) ht
  have q := nonneg m _ minus (by positivity) ht
  rw [rescale] at p q
  have hp := nonneg_of_mul_nonneg_right p (by positivity : 0 < (7:ℝ)^m)
  have hq := nonneg_of_mul_nonneg_right q (by positivity : 0 < (7:ℝ)^m)
  have hb : |eval m b t| ≤ 3 * eval m a t := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 3 * eval m a t)]
  exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

end
end Bound27.Interval
