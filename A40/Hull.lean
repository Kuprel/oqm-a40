import Mathlib.Tactic
/-!
# Certificate for the one-output convex hull
Use the octahedron of single-qubit stabilizers together with the eight
Clifford orientations of the input. Coordinates are unnormalized.
-/
namespace A40.Hull

variable {s a b c d hi lo : ℝ}

/-- A quartet where the signs of all three components agree with the
chosen output. The smallest absolute component is called c. -/
structure Aligned (s a b c d hi lo : ℝ) : Prop where
  root : s^2 = 7
  pos : 0 < s
  c0 : 0 ≤ c
  ca : c ≤ a
  cb : c ≤ b
  high : s * (hi - d) = a + b + c
  low : s * (lo - d) = c - a - b

theorem strict_margin (h : Aligned s a b c d hi lo) :
    14 * hi - 5 * (4*d) = 2 * (s * (a+b+c) - 3*d) := by
  rw [← h.high, ← mul_assoc s s, ← pow_two, h.root]
  ring

theorem hull_margin (h : Aligned s a b c d hi lo) :
    14*(hi+lo)-8*(4*d)-2*s*(hi+3*lo-4*d) = 4*(a+b+(s-2)*c-d) := by
  linear_combination (2*s-2)*h.high + (2*s-6)*h.low - 2*(hi+lo-2*d)*h.root

/-- Split into a cube corner, the first two axis states and the maximally
mixed state. Their four masses are nonnegative and sum to d. -/
theorem split (h : Aligned s a b c d hi lo)
    (pass : 14*(hi+lo)-8*(4*d)-2*s*(hi+3*lo-4*d) ≤ 0) :
    ∃ u v w z : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ z ∧ u+v+w+z = d ∧
      a = u/s+v ∧ b = u/s+w ∧ c = u/s := by
  rw [hull_margin h] at pass
  have hs := h.pos
  have hc := h.c0
  refine ⟨s*c,a-c,b-c,d-a-b-(s-2)*c,mul_nonneg hs.le hc,
    sub_nonneg.mpr h.ca, sub_nonneg.mpr h.cb, by linarith, by ring, ?_⟩
  rw [mul_div_cancel_left₀ _ hs.ne']
  exact ⟨by ring,by ring,rfl⟩

theorem no_gain (h : Aligned s a b c d hi lo)
    (pass : 14*(hi+lo)-8*(4*d)-2*s*(hi+3*lo-4*d) ≤ 0) :
    s * (a+b+c) ≤ 3*d := by
  obtain ⟨u,v,w,z,hu,hv,hw,hz,hs,ha,hb,hc⟩ := split h pass
  have hp := h.pos
  have h3 : s ≤ 3 := by nlinarith [h.root]
  rw [ha,hb,hc,← hs]
  have eq : s * (u / s) = u := mul_div_cancel₀ _ hp.ne'
  nlinarith [mul_le_mul_of_nonneg_right h3 hv, mul_le_mul_of_nonneg_right h3 hw]

/-- Short-circuit used by the enumerator. -/
theorem prefilter (hs : 2 < s) (hs' : s < 8/3) (hl : 0 ≤ lo)
    (hd : 0 < d) (hsq : 7 < 3*s) (f : 10*hi < 3*(4*d)) :
    14*hi < 5*(4*d) ∧ 14*(hi+lo)-8*(4*d)-2*s*(hi+3*lo-4*d) < 0 := by
  constructor
  · linarith
  have h := mul_lt_mul_of_pos_left f (show 0 < 14-2*s by linarith)
  nlinarith [mul_nonneg (show 0 ≤ 6*s-14 by linarith) hl,
    mul_lt_mul_of_pos_right hs' hd]

#print axioms split
#print axioms no_gain
#print axioms prefilter
end A40.Hull
