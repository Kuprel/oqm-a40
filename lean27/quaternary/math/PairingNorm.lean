import math.PairedCoordinates

/-! # A sum of norms for the signed weight enumerator -/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical

variable {ι : Type*} {m : ℕ} (e : Pairing m ι)

theorem wedges_rot (x : ι → Letter) :
    wedges e (rot • x) = ζ^m * wedges e x := by
  simp only [wedges,Pi.smul_apply,smul_eq_mul,bracket_rot,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

variable [Fintype ι] (C : Code ι)

def moment (e : Pairing m ι) (C : Code ι) (f : Letter → Eis) :=
  ∑ x : C, amplitude e f x.val

theorem moment_rotation {f : Letter → Eis} {k : ℕ}
    (rotates : ∀ a, f (rot*a) = ζ^k * f a) :
    moment e C f = ζ^(m+k) * moment e C f := by
  let r : C ≃ₗ[Letter] C := LinearEquiv.smulOfNeZero Letter C rot rot_ne
  rw [moment,Finset.mul_sum]
  refine Fintype.sum_equiv r.toEquiv.symm _ _ ?_
  intro c
  obtain ⟨x,rfl⟩ := r.surjective c
  rw [show r.toEquiv.symm (r x) = x from r.symm_apply_apply x]
  change amplitude e f (rot • x.val) = _
  rw [amplitude,wedges_rot,Pi.smul_apply,smul_eq_mul,rotates,amplitude,pow_add]
  ring

theorem value_moment_zero (h : m%3 ≠ 0) : moment e C value = 0 := by
  have ne : ζ^m ≠ 1 := by
    rw [← Nat.mod_add_div m 3,pow_add,pow_mul,ζ_cube,one_pow,mul_one]
    rcases show m%3 = 1 ∨ m%3 = 2 by omega with he|he <;> rw [he] <;> decide +kernel
  have eq : moment e C value = ζ^m * moment e C value :=
    moment_rotation e C (k:=0) (fun x => by rw [value_rot,pow_zero,one_mul])
  by_contra hn
  exact ne (mul_right_cancel₀ hn (eq.symm.trans (one_mul _).symm))

theorem cross_moment_zero (h : (m+1)%3 ≠ 0) : moment e C cross = 0 := by
  have ne : ζ^(m+1) ≠ 1 := by
    rw [← Nat.mod_add_div (m+1) 3,pow_add,pow_mul,ζ_cube,one_pow,mul_one]
    rcases show (m+1)%3 = 1 ∨ (m+1)%3 = 2 by omega with he|he <;> rw [he] <;> decide +kernel
  have eq := moment_rotation e C (f:=cross) (k:=1) (fun x => by rw [cross_rot,pow_one])
  by_contra hn
  exact ne (mul_right_cancel₀ hn (eq.symm.trans (one_mul _).symm))

theorem sum_moments (f : Letter → Eis) :
    ∑ x : C, ∑ y : C, amplitude e f x.val * star (amplitude e f y.val) =
      moment e C f * star (moment e C f) := by
  rw [moment,star_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem pairing_norm (h : Isotropic C) (d : Module.finrank Letter C = m) :
    4^shared e C * (3^(2*m+1) * total C) =
    moment e C value * star (moment e C value) +
      2 * (moment e C cross * star (moment e C cross)) := by
  have ex : (∑ t, contraction C (paired e t)) =
      ∑ x : C, ∑ y : C, ∑ t, kernel x.val (paired e t) y.val := by
    unfold contraction
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  apply mul_left_cancel₀ (pow_ne_zero m (by decide +kernel : (4:Eis) ≠ 0))
  rw [show (4 : Eis)^m * (4^shared e C * (3^(2*m+1) * total C)) =
    3^(2*m+1) * (4^shared e C * (4^m * total C)) by ring,← sum_paired e h d,ex]
  rw [Finset.mul_sum]
  have hw (x : C) : (3:Eis)^(2*m+1) * (∑ y : C, ∑ t, kernel x.val (paired e t) y.val) =
      ∑ y : C, 4^m * (amplitude e value x.val * star (amplitude e value y.val) +
          2 * (amplitude e cross x.val * star (amplitude e cross y.val))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => word_pair_identity e _ _
  simp only [hw]
  rw [← sum_moments,← sum_moments]
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]

end
end Theory.HermitianCode
