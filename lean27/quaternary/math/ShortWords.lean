import math.TripleComponent

/-! # Triple sums on supports of short words -/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

omit [DecidableEq ι] in
theorem value_scale (x : ι → Letter) {j : ℕ} (hw : weight x = 2*j) :
    3^Fintype.card ι = wordValue x * (-3)^j := by
  have le := weight_le x
  rw [hw] at le
  rw [value_weight x hw,mul_right_comm,← pow_add,
    show j+j = 2*j by omega,even_two.mul_right j |>.neg_pow,
    ← pow_add,Nat.add_sub_of_le le]

omit [DecidableEq ι] in
theorem value_ne (x : ι → Letter) {j : ℕ} (hw : weight x = 2*j) : wordValue x ≠ 0 :=
  left_ne_zero_of_mul (by rw [← value_scale x hw]; exact pow_ne_zero _ (by decide +kernel))

theorem Isotropic.triples_four (h : Isotropic C) {x : ι → Letter}
    (hx : x ∈ C) (hw : weight x = 4) : onTriples C x = project C ∅ ∅ := by
  have e := h.first_section hx
  have he : onSupport C x = 0 := by
    rw [onSupport,column_zero _ _ (by change weight x % 3 ≠ 0; omega),mul_zero]
  rw [short_section _ (Or.inl hw),value_scale x (j:=2) hw,mul_assoc] at e
  have eq := mul_left_cancel₀ (value_ne x (j:=2) hw) e
  rw [he,mul_zero,add_zero] at eq
  apply mul_left_cancel₀ (show (8:Eis) ≠ 0 by decide +kernel)
  linear_combination eq

theorem Isotropic.triples_six (h : Isotropic C) {x : ι → Letter}
    (hx : x ∈ C) (hw : weight x = 6) :
    2 * onTriples C x = -5 * project C ∅ ∅ := by
  have e := h.first_section hx
  have f := h.last_section hx
  rw [short_section _ (Or.inr hw),hw,value_scale x (j:=3) hw,mul_assoc] at e f
  have eq := mul_left_cancel₀ (value_ne x (j:=3) hw) e
  have fq := mul_left_cancel₀ (value_ne x (j:=3) hw) f
  apply mul_left_cancel₀ (show (36:Eis) ≠ 0 by decide +kernel)
  linear_combination 7*eq - 16*fq

end
end Theory.HermitianCode
