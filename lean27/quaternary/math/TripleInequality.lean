import math.OverlapEstimate
import math.ShortWords

/-! # An inequality for the third diagonal sum of any self-orthogonal code -/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

theorem component_times (C : Code ι) (w : ℕ) :
    (∑ T ∈ triples ι, component (shell C w) T * project C T ∅) =
      ∑ x ∈ shell C w, onTriples C x := by
  simp only [component,onTriples,sum_mul]
  exact sum_comm

theorem Isotropic.adjusted_action (h : Isotropic C) :
    2 * (∑ T ∈ triples ι, adjusted C T * project C T ∅) =
      -(((5 * (count C 6 : ℤ) + 4 * count C 4 : ℤ) : Eis)) * project C ∅ ∅ := by
  have e : 2 * (∑ x ∈ shell C 6, onTriples C x) =
      ∑ _x ∈ shell C 6, -5 * project C ∅ ∅ := by
    rw [mul_sum]
    exact sum_congr rfl fun x hx =>
      h.triples_six (in_shell.mp hx).1 (in_shell.mp hx).2
  have f : (∑ x ∈ shell C 4, onTriples C x) =
      ∑ _x ∈ shell C 4, project C ∅ ∅ :=
    sum_congr rfl fun x hx => h.triples_four (in_shell.mp hx).1 (in_shell.mp hx).2
  simp only [adjusted,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,component_times]
  rw [mul_sub,e,f,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,shell_card,shell_card]
  push_cast
  ring

theorem Isotropic.adjusted_cs (h : Isotropic C) (h2 : count C 2 = 0) :
    (5 * (count C 6 : ℤ) + 4 * count C 4)^2 * (project C ∅ ∅).norm ≤
      4 * estimate (count C 6) (count C 4) *
        ∑ T ∈ triples ι, (project C T ∅).norm := by
  have he := weighted_cs (triples ι) (fun _ => 1) (adjusted C)
    (fun T => star (project C T ∅)) (by simp)
  simp only [Int.cast_one,one_mul,star_star,QuadraticAlgebra.norm_star] at he
  have q := congrArg QuadraticAlgebra.norm h.adjusted_action
  rw [map_mul,show (2:Eis).norm = 4 by decide +kernel,map_mul,QuadraticAlgebra.norm_neg,
    QuadraticAlgebra.norm_intCast] at q
  simp only [Int.cast_id] at q
  rw [← q,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_right (h.overlap_estimate h2)
      (sum_nonneg fun _ _ => norm_nonneg _))) (by decide)

theorem triple_inequality {m : ℕ} {A : List ℕ} (h : Isotropic C)
    (len : Fintype.card ι = 2*m+1) (ha : HasSpectrum C A)
    (h2 : count C 2 = 0) (pos : 0 < signedSum m A) :
    2 * (5 * (count C 6 : ℤ) + 4 * count C 4)^2 * signedSum m A ≤
      estimate (count C 6) (count C 4) * sphereSum m 3 A := by
  have e := h.adjusted_cs h2
  rw [initial_value,spectrum_total h len ha,QuadraticAlgebra.norm_intCast,Int.cast_id] at e
  have f := column_energy h 3
  rw [initial_spectrum h len ha,sphere_diagonal h len ha,pow_succ] at f
  have g := mul_le_mul_of_nonneg_left f (show 0 ≤ estimate (count C 6) (count C 4) by
    unfold estimate;positivity)
  apply le_of_mul_le_mul_right _ pos
  change _ ≤ _ * ∑ T ∈ univ.powersetCard 3, (project C T ∅).norm at e
  linarith only [e,g]

end
end Theory.HermitianCode
