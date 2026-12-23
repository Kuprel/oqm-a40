import math.CodeOverlaps

/-! # The cross term for words that meet on three or four coordinates -/

namespace Theory.HermitianCode
noncomputable section
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

theorem color_pair : ∀ a b, color a * star (color b) = star (color (a^2*b)) := by
  decide +kernel

theorem color_min : ∀ a, -1 ≤ real2 (color a) := by decide +kernel

theorem triple_product : ∀ a b c : Letter, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a + (b + c) = 0 → a * (b * c) = 1 := by decide +kernel

def pairingTerm (x b : ι → Letter) (T : Finset ι) :=
  real2 (phase x T * star (phase b T))

def pairingSum (x b : ι → Letter) := ∑ T ∈ triples ι, pairingTerm x b T

omit [Fintype ι] in
theorem pairing_value (x b : ι → Letter) {T : Finset ι} (ht : T.card = 3) :
    pairingTerm x b T = real2 (color (∏ i ∈ T, x i^2*b i)) := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp ht
  rw [pairingTerm,phase,phase,star_prod,← prod_mul_distrib]
  simp only [color_pair,← star_prod,real2_star]
  simp [hij,hik,hjk,color_mul]

theorem pairing_support (x b : ι → Letter) (T : Finset ι)
    (hn : ¬T ⊆ overlap x b) : pairingTerm x b T = 0 := by
  unfold pairingTerm
  by_cases hs : T ⊆ supp x
  · have hb : ¬T ⊆ supp b := fun he => hn (subset_inter hs he)
    rw [phase_zero hb,star_zero,mul_zero,map_zero]
  · rw [phase_zero hs,zero_mul,map_zero]

theorem Isotropic.pairing_three (h : Isotropic C) {x b : ι → Letter}
    (hx : x ∈ C) (hb : b ∈ C) (ht : (overlap x b).card = 3) :
    pairingTerm x b (overlap x b) = 2 := by
  rw [pairing_value _ _ ht]
  have hn (i : ι) (hi : i ∈ overlap x b) : x i^2 * b i ≠ 0 := by
    obtain ⟨a,d⟩ := in_overlap.mp hi
    exact mul_ne_zero (pow_ne_zero _ a) d
  have hh := h x hx b hb
  rw [inner_overlap] at hh
  obtain ⟨i,j,k,hij,hik,hjk,he⟩ := card_eq_three.mp ht
  rw [he] at hn hh ⊢
  simp only [sum_insert (by simp [hij,hik] : i ∉ ({j,k} : Finset ι)),
    sum_insert (by simp [hjk] : j ∉ ({k} : Finset ι)),sum_singleton] at hh
  rw [prod_insert (by simp [hij,hik]),prod_insert (by simp [hjk]),prod_singleton,
    triple_product _ _ _ (hn i (by simp)) (hn j (by simp)) (hn k (by simp)) hh]
  decide +kernel

theorem Isotropic.pairing_lower (h : Isotropic C) {x b : ι → Letter}
    (hx : x ∈ C) (hb : b ∈ C) (wb : weight b = 4) :
    (if (overlap x b).card = 4 then -4 else 0) ≤ pairingSum x b := by
  by_cases hk : (overlap x b).card = 4
  · rw [if_pos hk,show (-4:ℤ) = -(((overlap x b).card.choose 3):ℤ) by rw [hk];decide,
      ← triple_count,← sum_neg_distrib]
    refine sum_le_sum fun T ht => ?_
    split
    · rw [pairing_value _ _ (mem_powersetCard.mp ht).2]
      exact color_min _
    · rename_i he
      rw [pairing_support _ _ _ he,neg_zero]
  rw [if_neg hk]
  have le := card_le_card (show overlap x b ⊆ supp b from inter_subset_right)
  rw [show (supp b).card = 4 from wb] at le
  refine sum_nonneg fun T ht => ?_
  by_cases hs : T ⊆ overlap x b
  · have hv := (mem_powersetCard.mp ht).2
    have := card_le_card hs
    rw [eq_of_subset_of_card_le hs (by omega),h.pairing_three hx hb (by omega)]
    decide
  · rw [pairing_support _ _ _ hs]

end
end Theory.HermitianCode
