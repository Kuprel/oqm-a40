import A40.CircuitTest

/-!
# The five-input branch is exactly on the boundary

This test uses nine Pauli quarter turns. It checks all 64 surviving
terms and relates the result to the physical postselection matrix.
-/
open A40.ManyBitPauli Matrix UnsolvedTargets
namespace A40.Five

def axes : List (Labels 5) :=
  [![3,0,0,0,0], ![3,1,1,1,1], ![1,2,2,2,2],
   ![2,1,2,0,1], ![1,1,3,2,1], ![2,1,0,1,2],
   ![2,1,3,0,0], ![0,2,3,0,0], ![0,2,3,0,0]]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
theorem totals :
    score axes 0 = ⟨0,64⟩ ∧ score axes 1 = ⟨64,0⟩ ∧
    score axes 2 = ⟨64,0⟩ ∧ score axes 3 = ⟨64,0⟩ := by
  decide +kernel

theorem boundary : ∃ U : Register 5, Magic.clifford U ∧
    (Magic.accepted (m:=4) U).trace.re = 4/49 ∧
    Real.sqrt 7 * (axis * Magic.accepted (m:=4) U).trace.re =
      3 * (Magic.accepted (m:=4) U).trace.re := by
  have hr := circuit_law axes
  obtain ⟨F,hF,inv⟩ := Action.exists_inverse hr
  obtain ⟨U,hu,hD⟩ := Action.realize hF
  have d := scaled (m:=4) hD false
  have a := scaled (m:=4) hD true
  obtain ⟨t0,t1,t2,t3⟩ := totals
  simp only [tally_cosets hr inv,Fin.sum_univ_four,← score_eq,t0,t1,t2,t3] at d a
  norm_num [test,Pair.value] at d a
  simp only [if_neg (by decide : (2:Fin 4) ≠ 0),if_neg (by decide : (3:Fin 4) ≠ 0)] at d a
  have pow : Real.sqrt 7 ^ 5 = 49 * Real.sqrt 7 := by
    rw [show Real.sqrt 7 ^ 5 = (Real.sqrt 7 ^ 2) ^ 2 * Real.sqrt 7 by ring,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
    norm_num
  rw [pow] at d a
  have success : (Magic.accepted (m:=4) U).trace.re = 4/49 := by
    apply mul_left_cancel₀ (show (Real.sqrt 7) ≠ 0 by positivity)
    linarith
  refine ⟨U,hu,success,?_⟩
  rw [success]
  linarith

#print axioms totals
#print axioms boundary
end A40.Five
