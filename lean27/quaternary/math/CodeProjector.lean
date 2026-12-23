import math.QuaternaryTensor
import math.EisensteinSums

/-!
# Positivity from the quaternary code

The kernel is a scalar multiple of a projection for the weighted
inner product. In particular its first column is controlled by its
diagonal, including when the top entry vanishes.
-/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

def project (C : Code ι) (S T : Finset ι) : Eis := ∑ x : C, tensor x.val S T

def diagonal (C : Code ι) (S : Finset ι) : ℤ := (project C S S).re

def scale (C : Code ι) : ℤ := Fintype.card C * 3^Fintype.card ι

theorem scale_pos (C : Code ι) : 0 < scale C := by
  unfold scale
  positivity

theorem Isotropic.fixed (h : Isotropic C) {x : ι → Letter} (hx : x ∈ C)
    (S T : Finset ι) : ∑ R, tensor x S R * project C R T =
      (3:Eis)^Fintype.card ι * project C S T := by
  simp only [project,mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.addLeft (⟨x,hx⟩ : C)) _ _ ?_
  intro y
  rw [tensor_mul,h x hx _ y.property,sign_zero,mul_one]
  rfl

theorem Isotropic.project_twice (h : Isotropic C) (S T : Finset ι) :
    ∑ R, project C S R * project C R T = (scale C : Eis) * project C S T := by
  conv_lhs =>
    arg 2; ext R
    rw [project,sum_mul]
  rw [Finset.sum_comm]
  simp only [fun x : C => h.fixed x.property S T,sum_const,card_univ,nsmul_eq_mul,
    scale,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,mul_assoc]

theorem Isotropic.adjoint (h : Isotropic C) (S T : Finset ι) :
    2^S.card * project C S T = 2^T.card * star (project C T S) := by
  simp only [project,star_sum,mul_sum]
  exact sum_congr rfl fun x _ => tensor_star x.val (h _ x.property _ x.property) S T

theorem Isotropic.gram (h : Isotropic C) (S T : Finset ι) :
    (∑ R, 2^R.card * (project C R S * star (project C R T))) =
      2^T.card * ((scale C : Eis) * project C T S) := by
  rw [← h.project_twice T S,Finset.mul_sum]
  refine sum_congr rfl fun R _ => ?_
  rw [← mul_assoc,← mul_assoc]
  have e := h.adjoint T R
  rw [e]
  ring

theorem Isotropic.gram_norm (h : Isotropic C) (S : Finset ι) :
    (∑ R, (2:ℤ)^R.card * (project C R S).norm) =
      2^S.card * (scale C * diagonal C S) := by
  have e := h.gram S S
  simp only [norm_eq] at e
  have he : ((∑ R, (2:ℤ)^R.card * (project C R S).norm : ℤ) : Eis) =
      (((2:ℤ)^S.card * scale C : ℤ) : Eis) * project C S S := by
    push_cast
    rw [e,mul_assoc]
  have q := congrArg QuadraticAlgebra.re he
  simpa only [QuadraticAlgebra.re_mul,QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast,mul_zero,zero_mul,add_zero,mul_assoc,diagonal,Int.cast_id] using q

theorem Isotropic.entry_bound (h : Isotropic C) (T : Finset ι) :
    (2:ℤ)^T.card * (project C T ∅).norm ≤ diagonal C ∅ * diagonal C T := by
  have he := weighted_cs (univ : Finset (Finset ι)) (fun R => 2^R.card)
    (fun R => project C R ∅) (fun R => project C R T) (by intros; positivity)
  push_cast at he
  rw [h.gram,h.gram_norm,h.gram_norm,card_empty,pow_zero,one_mul,
    map_mul,map_pow,map_mul,QuadraticAlgebra.norm_intCast] at he
  have htwo : (2:Eis).norm = 4 := by decide +kernel
  rw [htwo,show (4:ℤ) = 2^2 by norm_num,← pow_mul,mul_comm 2 T.card,pow_mul] at he
  have hs := scale_pos C
  simp only [Int.cast_id] at he
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℤ)^T.card * scale C ^2 by positivity)
  linarith

end
end Theory.HermitianCode
