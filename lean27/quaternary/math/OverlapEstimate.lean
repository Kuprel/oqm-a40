import math.TriplePairing
import math.RotationCount

/-! # An overlap estimate combining both short weight classes -/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

theorem Isotropic.mixed_row (h : Isotropic C) {x : ι → Letter} (hx : x ∈ shell C 6) :
    9 * (∑ b ∈ shell C 4, repeats x b) - 2 * (∑ b ∈ shell C 4, pairingSum x b) ≤
      12 * (count C 4 : ℤ) := by
  obtain ⟨cx,wx⟩ := in_shell.mp hx
  have one (b : ι → Letter) (hb : b ∈ shell C 4) :
      3 * (repeats x b + repeats x (rot • b) + repeats x (rot • (rot • b))) -
        2 * pairingSum x b ≤ 12 := by
    obtain ⟨cb,wb⟩ := in_shell.mp hb
    have e := three_repeats wx wb
    have f := h.pairing_lower cx cb wb
    split_ifs at e f <;> linarith
  have he := sum_le_sum one
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,
    sum_rot _ _ (fun b => repeats x (rot • b)),sum_rot _ _ (repeats x),
    sum_const,nsmul_eq_mul,shell_card] at he
  linarith

theorem Isotropic.adjusted_collisions (h : Isotropic C) (h2 : count C 2 = 0) :
    9 * collisions (shell C 6) -
      2 * (∑ x ∈ shell C 6, ∑ b ∈ shell C 4, pairingSum x b) ≤
      180 * (count C 6 : ℤ) + 12 * (count C 6 : ℤ) * count C 4 := by
  have one (x : ι → Letter) (hx : x ∈ shell C 6) :
      9 * (∑ y ∈ shell C 6, ((agree x y).card.choose 3 : ℤ)) -
      2 * (∑ b ∈ shell C 4, pairingSum x b) ≤ 180 + 12 * (count C 4 : ℤ) := by
    linarith only [h.six_row h2 hx,h.mixed_row hx]
  have he := sum_le_sum one
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,shell_card] at he
  exact he.trans_eq (by ring)

omit [DecidableEq ι] in
theorem mixed_product (F G : Finset (ι → Letter)) :
    (∑ T ∈ triples ι, real2 (component F T * star (component G T))) =
      ∑ x ∈ F, ∑ b ∈ G, pairingSum x b := by
  simp only [component,star_sum,sum_mul,map_sum]
  simp only [mul_sum,map_sum,pairingSum,pairingTerm]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

def adjusted (C : Code ι) (T : Finset ι) : Eis :=
  component (shell C 6) T - 2 * component (shell C 4) T

theorem adjusted_norm (a b : Eis) :
    (a-2*b).norm = a.norm + 4*b.norm - 2*real2 (a * star b) := by
  rw [norm_sub,map_mul,show (2:Eis).norm = 4 by decide +kernel,
    show a * star (2*b) = ((2:ℤ):Eis) * (a * star b) by simp [star_mul];ring,
    real2_mul_cast]

def estimate (L B : ℤ) := 180*L + 12*L*B + 144*B

theorem Isotropic.overlap_estimate (h : Isotropic C) (h2 : count C 2 = 0) :
    (∑ T ∈ triples ι, (adjusted C T).norm) ≤ estimate (count C 6) (count C 4) := by
  have h4 := triple_energy (shell C 4)
  rw [h.four_collisions h2] at h4
  simp only [adjusted,adjusted_norm,sum_sub_distrib,sum_add_distrib,← mul_sum,mixed_product,
    estimate]
  linarith only [h4,triple_energy (shell C 6),h.adjusted_collisions h2]

end
end Theory.HermitianCode
